#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
    (sort_char_array_spec : list Z -> list Z -> Prop)
    (copy_char_array_spec : list Z -> list Z -> Z -> list Z -> Prop)
    (anti_shuffle_spec : list Z -> list Z -> Prop)
*/

/*@ Import Coq Require Import p086_anti_shuffle */

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

void free_char_array(char *p, int init_size, int size)
/*@ With l
    Require size >= 0 && init_size >= size && Zlength(l) == size &&
            CharArray::full(p, size, l)
    Ensure emp
*/;

void sort_char_array(char *p, int n)
/*@ With l
    Require 0 <= n && Zlength(l) == n &&
            CharArray::full(p, n, l)
    Ensure exists out_l,
           sort_char_array_spec(l, out_l) &&
           CharArray::full(p, n, out_l)
*/;

void copy_char_array(char *dst, int off, char *src, int len, int cap)
/*@ With dst_l src_l
    Require 0 <= off && 0 <= len && off + len <= cap &&
            Zlength(dst_l) == cap && Zlength(src_l) == len &&
            CharArray::full(dst, cap, dst_l) *
            CharArray::full(src, len, src_l)
    Ensure exists out_l,
           copy_char_array_spec(dst_l, src_l, off, out_l) &&
           CharArray::full(dst, cap, out_l) *
           CharArray::full(src, len, src_l)
*/;

char *p086_anti_shuffle(char *s)
/*@ With l n
    Require 0 <= n && n + 1 < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return != 0 &&
           (exists out_l,
             anti_shuffle_spec(l, out_l) &&
             Zlength(out_l) == n &&
             (forall (k: Z), (0 <= k && k < n) => Znth(k, out_l, 0) != 0) &&
             CharArray::full(__return, n + 1, app(out_l, cons(0, nil)))) &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
{
    int n = strlen(s);
    int cap = n + 1;
    char *out = malloc_char_array(cap);
    char *cur = malloc_char_array(cap);
    int out_len = 0;
    int cur_len = 0;
    int i;

    for (i = 0; i < n; i++) {
        if (s[i] != 32) {
            cur[cur_len] = s[i];
            cur_len = cur_len + 1;
        } else {
            sort_char_array(cur, cur_len);
            copy_char_array(out, out_len, cur, cur_len, cap);
            out_len = out_len + cur_len;
            cur_len = 0;
            out[out_len] = 32;
            out_len = out_len + 1;
        }
    }

    sort_char_array(cur, cur_len);
    copy_char_array(out, out_len, cur, cur_len, cap);
    out_len = out_len + cur_len;
    free_char_array(cur, cap, cur_len);
    cur_len = 0;

    out[out_len] = 0;

    return out;
}
