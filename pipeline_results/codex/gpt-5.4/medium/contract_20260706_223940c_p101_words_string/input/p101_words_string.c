#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"

/*@ Extern Coq (WordsString::full : list Z -> list (list Z) -> Prop)
               (WordsString::prefix : Z -> list (list Z) -> list (list Z) -> Prop)
               (WordVec::store : Z -> Z -> Z -> list (list Z) -> Assertion)
*/

typedef struct {
    char **data;
    int size;
} StrArray;

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

char *alloc_char_buffer(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           CharArray::undef_full(__return, n)
*/;

char *copy_chars(char *dest, char *src, int n)
/*@ With bytes
    Require Zlength(bytes) == n &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) *
            CharArray::full(src, n, bytes)
    Ensure __return == dest &&
           CharArray::full(dest, n, bytes) *
           CharArray::full(src, n, bytes)
*/;

char **alloc_word_vec(int cap)
/*@ Require 0 <= cap && cap < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           WordVec::store(__return, 0, cap, nil)
*/;

char **grow_word_vec(char **data, int used, int old_cap, int new_cap)
/*@ With rows
    Require 0 <= used && used == Zlength(rows) &&
            used <= old_cap && old_cap < new_cap && new_cap < INT_MAX &&
            WordVec::store(data, used, old_cap, rows)
    Ensure (__return == 0 && WordVec::store(data, used, old_cap, rows)) ||
           WordVec::store(__return, used, new_cap, rows)
*/;

StrArray p101_words_string(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            n + n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure exists data size full_rows rows cap,
             __return.data == data &&
             __return.size == size &&
             WordsString::full(l, full_rows) &&
             WordsString::prefix(size, rows, full_rows) &&
             WordVec::store(data, size, cap, rows) &&
             CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
{
    StrArray out;
    int cap = 8;
    int start = -1;
    int n = strlen(s);
    out.size = 0;
    out.data = alloc_word_vec(cap);
    if (out.data == 0) {
        out.size = 0;
        return out;
    }
    for (int i = 0; i <= n; i++) {
        char ch = (i < n) ? s[i] : ' ';
        if (ch == ' ' || ch == ',') {
            if (start >= 0) {
                int len = i - start;
                char *w = alloc_char_buffer(len + 1);
                if (w == 0) return out;
                copy_chars(w, s + start, len);
                w[len] = '\0';
                if (out.size == cap) {
                    int new_cap = cap * 2;
                    char **tmp = grow_word_vec(out.data, out.size, cap, new_cap);
                    if (tmp == 0) return out;
                    out.data = tmp;
                    cap = new_cap;
                }
                out.data[out.size++] = w;
                start = -1;
            }
        } else if (start < 0) {
            start = i;
        }
    }
    return out;
}
