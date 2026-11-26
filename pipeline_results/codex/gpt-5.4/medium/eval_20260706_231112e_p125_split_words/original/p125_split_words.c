#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"

/*@ Extern Coq (strchr_spec : Z -> list Z -> Z -> Z -> Prop)
               (split_words_rows : list Z -> list (list Z))
*/

typedef struct {
    char **data;
    int size;
} StrArray;

void *malloc(int size)
/*@ Require 0 <= size && size <= INT_MAX
    Ensure __return != 0
*/;

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => (0 < Znth(k, l, 0) && Znth(k, l, 0) <= 127)) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

char *strchr(char *s, int c)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            0 <= c && c <= 127 &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => (0 < Znth(k, l, 0) && Znth(k, l, 0) <= 127)) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure CharArray::full(s, n + 1, app(l, cons(0, nil))) &&
           strchr_spec(s, l, c, __return)
*/;

StrArray *p125_split_words(char *txt)
/*@ With txt_chars n
    Require 0 <= n && n < INT_MAX &&
            n * sizeof(char *) <= INT_MAX &&
            Zlength(txt_chars) == n &&
            (forall (k: Z), (0 <= k && k < n) => (0 < Znth(k, txt_chars, 0) && Znth(k, txt_chars, 0) <= 127)) &&
            CharArray::full(txt, n + 1, app(txt_chars, cons(0, nil)))
    Ensure exists rows,
             rows == split_words_rows(txt_chars) &&
             __return != 0 &&
             __return->size == Zlength(rows) &&
             __return->data != 0 &&
             CharPtrArray2::full(__return->data, __return->size, rows) &&
             CharArray::full(txt, n + 1, app(txt_chars, cons(0, nil)))
*/
{
    StrArray *out;
    int n0;
    int has_whitespace;
    int has_comma;

    out = (StrArray *)malloc(sizeof(StrArray));
    out->data = (char **)0;
    out->size = 0;
    n0 = strlen(txt);
    has_whitespace = (strchr(txt, ' ') != (void *)0) ||
                     (strchr(txt, '\t') != (void *)0) ||
                     (strchr(txt, '\n') != (void *)0) ||
                     (strchr(txt, '\v') != (void *)0) ||
                     (strchr(txt, '\f') != (void *)0) ||
                     (strchr(txt, '\r') != (void *)0);
    has_comma = (strchr(txt, ',') != (void *)0);

    if (has_whitespace || has_comma) {
        int split_on_whitespace;
        int token_count;
        int in_token;
        int i;

        split_on_whitespace = has_whitespace;
        token_count = 0;
        in_token = 0;
        i = 0;
        while (i < n0) {
            char ch;
            int is_sep;

            ch = txt[i];
            if (split_on_whitespace) {
                is_sep = (ch == ' ') || (ch == '\t') || (ch == '\n') ||
                         (ch == '\v') || (ch == '\f') || (ch == '\r');
            } else {
                is_sep = (ch == ',');
            }

            if (is_sep) {
                if (in_token) {
                    token_count = token_count + 1;
                    in_token = 0;
                }
            } else {
                in_token = 1;
            }
            i = i + 1;
        }
        if (in_token) {
            token_count = token_count + 1;
        }

        out->size = token_count;
        out->data = (char **)malloc(token_count * sizeof(char *));

        {
            int start;
            int idx;

            start = -1;
            idx = 0;
            i = 0;
            while (i <= n0) {
                int is_sep;

                if (i == n0) {
                    is_sep = 1;
                } else {
                    char ch;

                    ch = txt[i];
                    if (split_on_whitespace) {
                        is_sep = (ch == ' ') || (ch == '\t') || (ch == '\n') ||
                                 (ch == '\v') || (ch == '\f') || (ch == '\r');
                    } else {
                        is_sep = (ch == ',');
                    }
                }

                if (is_sep) {
                    if (start >= 0) {
                        int word_len;
                        char *word;
                        int j;

                        word_len = i - start;
                        word = (char *)malloc(word_len + 1);
                        j = 0;
                        while (j < word_len) {
                            word[j] = txt[start + j];
                            j = j + 1;
                        }
                        word[word_len] = '\0';
                        out->data[idx] = word;
                        idx = idx + 1;
                        start = -1;
                    }
                } else if (start < 0) {
                    start = i;
                }
                i = i + 1;
            }

            out->size = idx;
            return out;
        }
    } else {
        int count;
        int digit_count;
        int tmp;
        int i;

        count = 0;
        i = 0;
        while (i < n0) {
            char ch;

            ch = txt[i];
            if (ch >= 'a' && ch <= 'z' && (ch % 2) == 0) {
                count = count + 1;
            }
            i = i + 1;
        }

        digit_count = 1;
        tmp = count;
        while (tmp >= 10) {
            digit_count = digit_count + 1;
            tmp = tmp / 10;
        }

        out->size = 1;
        out->data = (char **)malloc(sizeof(char *));
        out->data[0] = (char *)malloc(digit_count + 1);
        out->data[0][digit_count] = '\0';
        tmp = count;
        i = digit_count - 1;
        while (i >= 0) {
            out->data[0][i] = (char)('0' + (tmp % 10));
            tmp = tmp / 10;
            i = i - 1;
        }
        return out;
    }
}
