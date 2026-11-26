/*
For a given string, flip lowercase characters to uppercase && uppercase to lowercase.
>>> flip_case("Hello")
"hELLO"
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (flip_case_char : Z -> Z) */
/*@ Extern Coq (flip_case_list : list Z -> list Z) */
/*@ Import Coq Require Import p027_filp_case */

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

char *p027_filp_case(char *str)
/*@ With l n
    Require 0 <= n && n < INT_MAX - 1 &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) =>
                0 < Znth(k, l, 0) && Znth(k, l, 0) < 128) &&
            CharArray::full(str, n + 1, app(l, cons(0, nil)))
    Ensure Zlength(flip_case_list(l)) == n &&
           (forall (k: Z), (0 <= k && k < n) =>
               0 < Znth(k, flip_case_list(l), 0) &&
               Znth(k, flip_case_list(l), 0) < 128) &&
           CharArray::full(str, n + 1, app(l, cons(0, nil))) *
           CharArray::full(__return, n + 1, app(flip_case_list(l), cons(0, nil)))
*/
{
    int i;
    int n = strlen(str);
    char *out = malloc_char_array(n + 1);

    for (i = 0; i < n; i++) {
        int w = str[i];
        if (w >= 97 && w <= 122) {
            w = w - 32;
        } else if (w >= 65 && w <= 90) {
            w = w + 32;
        }
        out[i] = w;
    }
    out[n] = 0;
    return out;
}
