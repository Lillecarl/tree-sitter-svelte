#include "tag.h"
#include "tree_sitter/parser.h"

#include <wctype.h>

enum TokenType {
    START_TAG_NAME,
    SCRIPT_START_TAG_NAME,
    STYLE_START_TAG_NAME,
    END_TAG_NAME,
    ERRONEOUS_END_TAG_NAME,
    SELF_CLOSING_TAG_DELIMITER,
    IMPLICIT_END_TAG,
    RAW_TEXT,
    COMMENT,
    SVELTE_RAW_TEXT,
    SVELTE_RAW_TEXT_EACH,
    SVELTE_RAW_TEXT_SNIPPET_ARGUMENTS,
    SVELTE_RAW_TEXT_SNIPPET_TYPE_PARAMETERS,
    AT,
    HASH,
    SLASH,
    COLON,
};

typedef struct {
    Array(Tag) tags;
} Scanner;

#define MAX(a, b) ((a) > (b) ? (a) : (b))

static inline void advance(TSLexer *lexer) { lexer->advance(lexer, false); }

static inline void skip(TSLexer *lexer) { lexer->advance(lexer, true); }

static unsigned serialize(Scanner *scanner, char *buffer) {
    uint16_t tag_count = scanner->tags.size > UINT16_MAX ? UINT16_MAX : scanner->tags.size;
    uint16_t serialized_tag_count = 0;

    unsigned size = sizeof(tag_count);
    memcpy(&buffer[size], &tag_count, sizeof(tag_count));
    size += sizeof(tag_count);

    for (; serialized_tag_count < tag_count; serialized_tag_count++) {
        Tag tag = scanner->tags.contents[serialized_tag_count];
        if (tag.type == CUSTOM) {
            unsigned name_length = tag.custom_tag_name.size;
            if (name_length > UINT8_MAX) {
                name_length = UINT8_MAX;
            }
            if (size + 2 + name_length >= TREE_SITTER_SERIALIZATION_BUFFER_SIZE) {
                break;
            }
            buffer[size++] = (char)tag.type;
            buffer[size++] = (char)name_length;
            memcpy(&buffer[size], tag.custom_tag_name.contents, name_length);
            size += name_length;
        } else {
            if (size + 1 >= TREE_SITTER_SERIALIZATION_BUFFER_SIZE) {
                break;
            }
            buffer[size++] = (char)tag.type;
        }
    }

    memcpy(&buffer[0], &serialized_tag_count, sizeof(serialized_tag_count));
    return size;
}

static void deserialize(Scanner *scanner, const char *buffer, unsigned length) {
    for (unsigned i = 0; i < scanner->tags.size; i++) {
        tag_free(&scanner->tags.contents[i]);
    }
    array_clear(&scanner->tags);

    if (length > 0) {
        unsigned size = 0;
        uint16_t tag_count = 0;
        uint16_t serialized_tag_count = 0;

        memcpy(&serialized_tag_count, &buffer[size], sizeof(serialized_tag_count));
        size += sizeof(serialized_tag_count);

        memcpy(&tag_count, &buffer[size], sizeof(tag_count));
        size += sizeof(tag_count);

        array_reserve(&scanner->tags, tag_count);
        if (tag_count > 0) {
            unsigned iter = 0;
            for (iter = 0; iter < serialized_tag_count; iter++) {
                Tag tag = tag_new();
                tag.type = (TagType)buffer[size++];
                if (tag.type == CUSTOM) {
                    uint16_t name_length = (uint8_t)buffer[size++];
                    array_reserve(&tag.custom_tag_name, name_length);
                    tag.custom_tag_name.size = name_length;
                    memcpy(tag.custom_tag_name.contents, &buffer[size], name_length);
                    size += name_length;
                }
                array_push(&scanner->tags, tag);
            }
            // add zero tags if we didn't read enough, this is because the
            // buffer had no more room but we held more tags.
            for (; iter < tag_count; iter++) {
                array_push(&scanner->tags, tag_new());
            }
        }
    }
}

// JavaScript whitespace. `iswspace` depends on the locale, and leaves out the
// no-break spaces.
static inline bool is_javascript_space(int32_t c) {
    return iswspace(c) || c == 0xA0 || c == 0x1680 || (c >= 0x2000 && c <= 0x200A) || c == 0x2028 || c == 0x2029 ||
           c == 0x202F || c == 0x205F || c == 0x3000 || c == 0xFEFF;
}

// The characters of a JavaScript identifier. Component names are made of these
// too.
static inline bool is_javascript_word(int32_t c) {
    return iswalnum(c) || c == '_' || c == '$' || (c >= 0x80 && !is_javascript_space(c));
}

static String scan_tag_name(TSLexer *lexer) {
    String tag_name = array_new();
    while (is_javascript_word(lexer->lookahead) || lexer->lookahead == '-' || lexer->lookahead == ':' ||
           lexer->lookahead == '.') {
        // In `tree-sitter-html`, this is where each character is uppercased,
        // but we're preserving the original case. Why?
        //
        // The comparisons for HTML are case-insensitive, since browsers parse
        // HTML tag names in a case-insensitive manner. But Svelte enforces
        // that all usages of plain HTML are in lowercase! Imported Svelte
        // components, on the other hand, must have an initial capital letter.
        //
        // For the purposes of this parser, we'll enforce HTML's rules about
        // containment and void tags only on all-lowercase tag names.
        //
        // There are some hypothetical tag names that we could confidently flag
        // as invalid — element names like `inupt` that fail to meet the naming
        // requirements for both custom elements and Svelte components. We can
        // leave that for later, though.
        array_push(&tag_name, lexer->lookahead);
        advance(lexer);
    }
    return tag_name;
}

static bool scan_comment(TSLexer *lexer) {
    if (lexer->lookahead != '-') {
        return false;
    }
    advance(lexer);
    if (lexer->lookahead != '-') {
        return false;
    }
    advance(lexer);

    unsigned dashes = 0;
    while (lexer->lookahead) {
        switch (lexer->lookahead) {
            case '-':
                ++dashes;
                break;
            case '>':
                if (dashes >= 2) {
                    lexer->result_symbol = COMMENT;
                    advance(lexer);
                    lexer->mark_end(lexer);
                    return true;
                }
                dashes = 0;
                break;
            default:
                dashes = 0;
        }
        advance(lexer);
    }
    return false;
}

static bool scan_javascript(TSLexer *lexer, int32_t open, int32_t close, bool *found_as);

// After consuming a forward slash and seeing an asterisk immediately after it,
// call this function to advance the lexer to the end of the JavaScript block
// comment.
static bool scan_javascript_block_comment(TSLexer *lexer) {
    if (lexer->lookahead != '*') {
        return false;
    }
    advance(lexer);
    while (lexer->lookahead) {
        switch (lexer->lookahead) {
            case '*':
                advance(lexer);
                if (lexer->lookahead == '/') {
                    advance(lexer);
                    return true;
                }
                break;
            default:
                advance(lexer);
        }
    }
    return false;
}

// After consuming a forward slash and seeing another forward slash immediately
// after it, call this function to advance the lexer to the end of the
// JavaScript line comment.
static bool scan_javascript_line_comment(TSLexer *lexer) {
    if (lexer->lookahead != '/') {
        return false;
    }
    advance(lexer);
    while (lexer->lookahead) {
        switch (lexer->lookahead) {
            case '\n':
            case '\r':
                advance(lexer);
                return true;
            default:
                advance(lexer);
        }
    }
    return false;
}

// When you see a single or double quote that starts a string, call this
// function to scan through until the end of the quoted string.
static bool scan_javascript_quoted_string(TSLexer *lexer, int32_t delimiter) {
    if (lexer->lookahead != delimiter) {
        return false;
    }
    advance(lexer);
    while (lexer->lookahead) {
        switch (lexer->lookahead) {
            case '\\':
                // Escape character. Advance again.
                advance(lexer);
                advance(lexer);
                break;
            default:
                if (lexer->lookahead == delimiter) {
                    advance(lexer);
                    return true;
                }
                advance(lexer);
        }
    }
    return false;
}

// When you see a backtick in a JavaScript context, call this function to scan
// through until the end of the template string.
static bool scan_javascript_template_string(TSLexer *lexer) {
    if (lexer->lookahead != '`') {
        return false;
    }
    advance(lexer);
    while (lexer->lookahead) {
        switch (lexer->lookahead) {
            case '$':
                advance(lexer);
                if (lexer->lookahead == '{') {
                    advance(lexer);
                    if (scan_javascript(lexer, '{', '}', NULL)) {
                        advance(lexer);
                    }
                }
                break;
            case '\\':
                // Escape character. Advance again.
                advance(lexer);
                advance(lexer);
                break;
            case '`':
                advance(lexer);
                return true;
            default:
                advance(lexer);
        }
    }
    return false;
}

// Keywords that expect an operand after them, so that a `/` which follows one
// starts a regular expression instead of a division. `of` isn't here, because it
// can be a variable.
static const char *const OPERAND_KEYWORDS[] = {
    "await", "case", "delete", "do",     "else", "in",    "instanceof",
    "new",   "return", "throw", "typeof", "void", "yield",
};

static bool is_operand_keyword(const char *word) {
    for (unsigned i = 0; i < sizeof(OPERAND_KEYWORDS) / sizeof(OPERAND_KEYWORDS[0]); i++) {
        if (strcmp(word, OPERAND_KEYWORDS[i]) == 0) {
            return true;
        }
    }
    return false;
}

// After consuming the opening slash of a JavaScript regular expression, call
// this function to advance the lexer past the closing slash. A regular
// expression can't span lines.
static void scan_javascript_regex(TSLexer *lexer) {
    bool in_class = false;
    while (!lexer->eof(lexer)) {
        switch (lexer->lookahead) {
            case '\n':
            case '\r':
                return;
            case '\\':
                advance(lexer);
                if (lexer->lookahead == '\n' || lexer->lookahead == '\r') {
                    return;
                }
                break;
            case '[':
                in_class = true;
                break;
            case ']':
                in_class = false;
                break;
            case '/':
                if (!in_class) {
                    advance(lexer);
                    return;
                }
                break;
            default:
                break;
        }
        advance(lexer);
    }
}

// Advance the lexer to the next unbalanced `close` character in JavaScript or
// TypeScript code, without consuming it. Delimiters inside comments, strings,
// template strings and regular expressions don't count.
//
// If `found_as` isn't NULL, also stop at the first `as` keyword that is outside
// all brackets. The token then ends just before that keyword.
static bool scan_javascript(TSLexer *lexer, int32_t open, int32_t close, bool *found_as) {
    unsigned level = 0;
    // The depth of all kinds of brackets together.
    unsigned nesting = 0;
    // Whether the next token is an operand. This is what tells a regular
    // expression from a division.
    bool expects_operand = true;
    bool after_dot = false;
    bool is_first_token = true;

    while (!lexer->eof(lexer)) {
        int32_t c = lexer->lookahead;

        if (is_javascript_space(c)) {
            advance(lexer);
            continue;
        }

        if (is_javascript_word(c)) {
            bool can_be_as = found_as != NULL && nesting == 0 && !is_first_token && !after_dot && c == 'a';
            if (can_be_as) {
                lexer->mark_end(lexer);
            }
            is_first_token = false;

            char word[12] = {0};
            unsigned length = 0;
            while (is_javascript_word(lexer->lookahead)) {
                if (length < sizeof(word) - 1) {
                    word[length] = lexer->lookahead < 0x80 ? (char)lexer->lookahead : '?';
                }
                length++;
                advance(lexer);
            }
            if (can_be_as && strcmp(word, "as") == 0 && is_javascript_space(lexer->lookahead)) {
                *found_as = true;
                return true;
            }
            expects_operand = !after_dot && length < sizeof(word) && is_operand_keyword(word);
            after_dot = false;
            continue;
        }

        if (c == close && level == 0) {
            return true;
        }

        is_first_token = false;
        bool was_after_dot = after_dot;
        after_dot = false;

        switch (c) {
            case '/':
                advance(lexer);
                if (lexer->lookahead == '*') {
                    scan_javascript_block_comment(lexer);
                    after_dot = was_after_dot;
                } else if (lexer->lookahead == '/') {
                    scan_javascript_line_comment(lexer);
                    after_dot = was_after_dot;
                } else if (expects_operand) {
                    scan_javascript_regex(lexer);
                    expects_operand = false;
                } else {
                    expects_operand = true;
                }
                continue;
            case '"':
            case '\'':
                scan_javascript_quoted_string(lexer, c);
                expects_operand = false;
                continue;
            case '`':
                scan_javascript_template_string(lexer);
                expects_operand = false;
                continue;
            case '.':
                advance(lexer);
                if (lexer->lookahead == '.') {
                    // The spread operator.
                    while (lexer->lookahead == '.') {
                        advance(lexer);
                    }
                    expects_operand = true;
                } else {
                    after_dot = true;
                }
                continue;
            case '+':
            case '-':
                advance(lexer);
                if (lexer->lookahead == c) {
                    // `x++ / 2` divides, `++/a/.lastIndex` doesn't.
                    advance(lexer);
                } else {
                    expects_operand = true;
                }
                continue;
            case '#':
                // A private name, which can be a keyword: `this.#in / 2`.
                advance(lexer);
                after_dot = true;
                continue;
            case '!':
                // Either a prefix operator or a TypeScript non-null assertion,
                // neither of which changes what comes next.
                break;
            case '(':
            case '[':
            case '{':
                nesting++;
                expects_operand = true;
                break;
            case ')':
            case ']':
            case '}':
                if (nesting > 0) {
                    nesting--;
                }
                expects_operand = false;
                break;
            default:
                expects_operand = true;
                break;
        }

        if (c == open) {
            level++;
        } else if (c == close) {
            level--;
        }
        advance(lexer);
    }
    return false;
}

static bool scan_raw_text(Scanner *scanner, TSLexer *lexer) {
    if (scanner->tags.size == 0) {
        return false;
    }

    lexer->mark_end(lexer);

    const char *end_delimiter = array_back(&scanner->tags)->type == SCRIPT ? "</SCRIPT" : "</STYLE";

    unsigned delimiter_index = 0;
    while (lexer->lookahead) {
        if ((char)towupper(lexer->lookahead) == end_delimiter[delimiter_index]) {
            delimiter_index++;
            advance(lexer);
            if (delimiter_index == strlen(end_delimiter)) {
                // Only whitespace can be between the name and the `>`.
                while (iswspace(lexer->lookahead)) {
                    advance(lexer);
                }
                if (lexer->eof(lexer) || lexer->lookahead == '>') {
                    break;
                }
                delimiter_index = 0;
                lexer->mark_end(lexer);
            }
        } else if (delimiter_index > 0) {
            // Look at this character again: it can start the delimiter.
            delimiter_index = 0;
            lexer->mark_end(lexer);
        } else {
            advance(lexer);
            lexer->mark_end(lexer);
        }
    }

    lexer->result_symbol = RAW_TEXT;
    return true;
}

// Like `scan_svelte_raw_text`, but designed to operate inside the parentheses
// of a `#snippet` definition. Consumes everything until just before the next
// balanced parenthesis.
static bool scan_svelte_raw_text_snippet(TSLexer *lexer) {
    while (iswspace(lexer->lookahead)) {
        skip(lexer);
    }
    lexer->result_symbol = SVELTE_RAW_TEXT_SNIPPET_ARGUMENTS;
    if (lexer->lookahead == ')') {
        return false;
    }
    if (scan_javascript(lexer, '(', ')', NULL)) {
        lexer->mark_end(lexer);
        return true;
    }
    return false;
}

// Consumes the type parameters of a `#snippet` definition, up to the `>` that
// closes them. The `>` of an arrow in a function type doesn't close anything.
static bool scan_svelte_raw_text_snippet_type_parameters(TSLexer *lexer) {
    while (iswspace(lexer->lookahead)) {
        skip(lexer);
    }
    if (lexer->lookahead == '>') {
        return false;
    }
    unsigned level = 0;
    while (!lexer->eof(lexer)) {
        switch (lexer->lookahead) {
            case '/':
                advance(lexer);
                if (lexer->lookahead == '*') {
                    scan_javascript_block_comment(lexer);
                } else if (lexer->lookahead == '/') {
                    scan_javascript_line_comment(lexer);
                }
                continue;
            case '"':
            case '\'':
                scan_javascript_quoted_string(lexer, lexer->lookahead);
                continue;
            case '`':
                scan_javascript_template_string(lexer);
                continue;
            case '=':
                advance(lexer);
                if (lexer->lookahead == '>') {
                    advance(lexer);
                }
                continue;
            case '<':
                level++;
                break;
            case '>':
                if (level == 0) {
                    lexer->mark_end(lexer);
                    lexer->result_symbol = SVELTE_RAW_TEXT_SNIPPET_TYPE_PARAMETERS;
                    return true;
                }
                level--;
                break;
            default:
                break;
        }
        advance(lexer);
    }
    return false;
}

static bool scan_svelte_raw_text(TSLexer *lexer, const bool *valid_symbols) {
    while (iswspace(lexer->lookahead)) {
        skip(lexer);
    }

    if ((lexer->lookahead == '@' && valid_symbols[AT]) || (lexer->lookahead == '#' && valid_symbols[HASH]) ||
        (lexer->lookahead == ':' && valid_symbols[COLON])) {
        return false;
    }

    // The presence of a special Svelte sigil disqualifies this as a raw text
    // node. This helps us distinguish those nodes from things like `{:else}`.
    bool has_sigil = lexer->lookahead == '@' || lexer->lookahead == '#' || lexer->lookahead == ':';
    if (has_sigil) {
        return false;
    }

    // `{}` isn't a valid `svelte_raw_text` node.
    if (lexer->lookahead == '}') {
        return false;
    }

    // Between elements, a slash starts either a comment or a tag like `{/if}`,
    // never a regular expression. `#` is only valid there.
    if (lexer->lookahead == '/' && (valid_symbols[SLASH] || valid_symbols[HASH])) {
        advance(lexer);
        if (lexer->lookahead == '*') {
            scan_javascript_block_comment(lexer);
        } else if (lexer->lookahead == '/') {
            scan_javascript_line_comment(lexer);
        } else {
            return false;
        }
    }

    bool found_as = false;
    if (!scan_javascript(lexer, '{', '}', valid_symbols[SVELTE_RAW_TEXT_EACH] ? &found_as : NULL)) {
        return false;
    }

    if (!found_as) {
        // `{#each items}` has no `as`, so there's nothing special about it.
        lexer->mark_end(lexer);
    }
    lexer->result_symbol = found_as ? SVELTE_RAW_TEXT_EACH : SVELTE_RAW_TEXT;
    return true;
}

static inline void pop_tag(Scanner *scanner) {
    Tag popped_tag = array_pop(&scanner->tags);
    tag_free(&popped_tag);
}

static bool scan_implicit_end_tag(Scanner *scanner, TSLexer *lexer) {
    Tag *parent = scanner->tags.size == 0 ? NULL : array_back(&scanner->tags);

    bool is_closing_tag = false;
    if (lexer->lookahead == '/') {
        is_closing_tag = true;
        advance(lexer);
    } else {
        if (parent && tag_is_void(parent)) {
            pop_tag(scanner);
            lexer->result_symbol = IMPLICIT_END_TAG;
            return true;
        }
    }

    String tag_name = scan_tag_name(lexer);
    if (tag_name.size == 0 && !lexer->eof(lexer)) {
        array_delete(&tag_name);
        return false;
    }

    Tag next_tag = tag_for_name(tag_name);

    if (is_closing_tag) {
        // The tag correctly closes the topmost element on the stack
        if (scanner->tags.size > 0 && tag_eq(array_back(&scanner->tags), &next_tag)) {
            tag_free(&next_tag);
            return false;
        }

        // Otherwise, dig deeper and queue implicit end tags (to be nice in
        // the case of malformed Svelte)
        for (unsigned i = scanner->tags.size; i > 0; i--) {
            if (scanner->tags.contents[i - 1].type == next_tag.type) {
                pop_tag(scanner);
                lexer->result_symbol = IMPLICIT_END_TAG;
                tag_free(&next_tag);
                return true;
            }
        }
    } else if (parent &&
               (!tag_can_contain(parent, &next_tag) ||
                ((parent->type == HTML || parent->type == HEAD || parent->type == BODY) && lexer->eof(lexer)))) {
        pop_tag(scanner);
        lexer->result_symbol = IMPLICIT_END_TAG;
        tag_free(&next_tag);
        return true;
    }

    tag_free(&next_tag);
    return false;
}

static bool scan_start_tag_name(Scanner *scanner, TSLexer *lexer) {
    String tag_name = scan_tag_name(lexer);

    if (tag_name.size == 0) {
        array_delete(&tag_name);
        return false;
    }

    Tag tag = tag_for_name(tag_name);
    array_push(&scanner->tags, tag);
    switch (tag.type) {
        case SCRIPT:
            lexer->result_symbol = SCRIPT_START_TAG_NAME;
            break;
        case STYLE:
            lexer->result_symbol = STYLE_START_TAG_NAME;
            break;
        default:
            lexer->result_symbol = START_TAG_NAME;
            break;
    }

    return true;
}

static bool scan_end_tag_name(Scanner *scanner, TSLexer *lexer) {
    String tag_name = scan_tag_name(lexer);

    if (tag_name.size == 0) {
        array_delete(&tag_name);
        return false;
    }

    Tag tag = tag_for_name(tag_name);
    if (scanner->tags.size > 0 && tag_eq(array_back(&scanner->tags), &tag)) {
        pop_tag(scanner);
        lexer->result_symbol = END_TAG_NAME;
    } else {
        lexer->result_symbol = ERRONEOUS_END_TAG_NAME;
    }

    tag_free(&tag);
    return true;
}

// Scans what a slash can start inside a tag: `/>`, or a JavaScript comment
// between the attributes.
static bool scan_slash_in_tag(Scanner *scanner, TSLexer *lexer) {
    advance(lexer);
    if (lexer->lookahead == '*') {
        if (!scan_javascript_block_comment(lexer)) {
            return false;
        }
        lexer->mark_end(lexer);
        lexer->result_symbol = COMMENT;
        return true;
    }
    if (lexer->lookahead == '/') {
        while (!lexer->eof(lexer) && lexer->lookahead != '\n' && lexer->lookahead != '\r') {
            advance(lexer);
        }
        lexer->mark_end(lexer);
        lexer->result_symbol = COMMENT;
        return true;
    }
    if (lexer->lookahead == '>') {
        advance(lexer);
        if (scanner->tags.size > 0) {
            pop_tag(scanner);
            lexer->result_symbol = SELF_CLOSING_TAG_DELIMITER;
        }
        return true;
    }
    return false;
}

static bool scan(Scanner *scanner, TSLexer *lexer, const bool *valid_symbols) {
    if (valid_symbols[RAW_TEXT] && !valid_symbols[START_TAG_NAME] && !valid_symbols[END_TAG_NAME]) {
        return scan_raw_text(scanner, lexer);
    }

    if (valid_symbols[SVELTE_RAW_TEXT_SNIPPET_ARGUMENTS]) {
        return scan_svelte_raw_text_snippet(lexer);
    }

    if (valid_symbols[SVELTE_RAW_TEXT_SNIPPET_TYPE_PARAMETERS]) {
        return scan_svelte_raw_text_snippet_type_parameters(lexer);
    }

    if (valid_symbols[SVELTE_RAW_TEXT] || valid_symbols[SVELTE_RAW_TEXT_EACH]) {
        return scan_svelte_raw_text(lexer, valid_symbols);
    }

    while (iswspace(lexer->lookahead)) {
        skip(lexer);
    }

    switch (lexer->lookahead) {
        case '<':
            lexer->mark_end(lexer);
            advance(lexer);

            if (lexer->lookahead == '!') {
                advance(lexer);
                return scan_comment(lexer);
            }

            if (valid_symbols[IMPLICIT_END_TAG]) {
                return scan_implicit_end_tag(scanner, lexer);
            }
            break;

        case '{':
        case '\0':
            if (valid_symbols[IMPLICIT_END_TAG]) {
                return scan_implicit_end_tag(scanner, lexer);
            }
            break;

        case '/':
            if (valid_symbols[SELF_CLOSING_TAG_DELIMITER]) {
                return scan_slash_in_tag(scanner, lexer);
            }
            break;

        default:
            if ((valid_symbols[START_TAG_NAME] || valid_symbols[END_TAG_NAME]) && !valid_symbols[RAW_TEXT]) {
                return valid_symbols[START_TAG_NAME] ? scan_start_tag_name(scanner, lexer)
                                                     : scan_end_tag_name(scanner, lexer);
            }
    }

    return false;
}

void *tree_sitter_svelte_external_scanner_create() {
    Scanner *scanner = (Scanner *)ts_calloc(1, sizeof(Scanner));
    return scanner;
}

bool tree_sitter_svelte_external_scanner_scan(void *payload, TSLexer *lexer, const bool *valid_symbols) {
    Scanner *scanner = (Scanner *)payload;
    return scan(scanner, lexer, valid_symbols);
}

unsigned tree_sitter_svelte_external_scanner_serialize(void *payload, char *buffer) {
    Scanner *scanner = (Scanner *)payload;
    return serialize(scanner, buffer);
}

void tree_sitter_svelte_external_scanner_deserialize(void *payload, const char *buffer, unsigned length) {
    Scanner *scanner = (Scanner *)payload;
    deserialize(scanner, buffer, length);
}

void tree_sitter_svelte_external_scanner_destroy(void *payload) {
    Scanner *scanner = (Scanner *)payload;
    for (unsigned i = 0; i < scanner->tags.size; i++) {
        tag_free(array_get(&scanner->tags, i));
    }
    array_delete(&scanner->tags);
    ts_free(scanner);
}
