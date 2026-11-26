#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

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

int is_pal_suffix(char *s, int start, int n)
/*@ With l
    Require 0 <= start && start <= n &&
            0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure (__return == 1 =>
                (forall (k: Z), (0 <= k && k < n - start) =>
                    Znth(start + k, l, 0) == Znth(n - 1 - k, l, 0))) &&
           (__return == 0 =>
                (exists k,
                    0 <= k && k < n - start &&
                    Znth(start + k, l, 0) != Znth(n - 1 - k, l, 0))) &&
           (__return == 0 || __return == 1) &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
{
    int i = start;
    int j = n - 1;

    if (start == n) {
        return 1;
    }

    while (i < j) {
        if (s[i] != s[j]) {
            return 0;
        }
        i = i + 1;
        j = j - 1;
    }
    return 1;
}

char *p010_make_palindrome(char *str)
/*@ With l n
    Require 0 <= n && 2 * n + 1 < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(str, n + 1, app(l, cons(0, nil)))
    Ensure exists res,
             __return != 0 &&
             (exists suffix, res == app(l, suffix)) &&
             (forall (k: Z), (0 <= k && k < Zlength(res)) =>
                 Znth(k, res, 0) == Znth(Zlength(res) - 1 - k, res, 0)) &&
             (forall (cand: list Z),
                 ((exists suffix2, cand == app(l, suffix2)) &&
                  (forall (k: Z), (0 <= k && k < Zlength(cand)) =>
                      Znth(k, cand, 0) == Znth(Zlength(cand) - 1 - k, cand, 0)))
                 => Zlength(res) <= Zlength(cand)) &&
             CharArray::full(__return, Zlength(res) + 1, app(res, cons(0, nil))) *
             CharArray::full(str, n + 1, app(l, cons(0, nil)))
*/
{
    int n = strlen(str);
    int best = n;
    int i;

    for (i = 0; i < n; i++) {
        if (best == n) {
            int ok = is_pal_suffix(str, i, n);
            if (ok == 1) {
                best = i;
            }
        }
    }

    if (best == n) {
        best = 0;
    }

    int out_len = n + best;
    char *out = malloc_char_array(out_len + 1);

    for (i = 0; i < n; i++) {
        out[i] = str[i];
    }

    int k;

    for (k = 0; k < best; k++) {
        out[n + k] = str[best - 1 - k];
    }

    out[out_len] = 0;

    return out;
}
