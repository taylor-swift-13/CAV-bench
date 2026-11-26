/*
p038_decode_cyclic takes as input a string encoded with encode_cyclic and returns
the decoded string. Only p038_decode_cyclic is verified for problem 38.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (decode_cyclic_spec : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import p038_decode_cyclic */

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

char *p038_decode_cyclic(char *s)
/*@ With l n
    Require 0 <= n && n + 1 < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure exists out,
             decode_cyclic_spec(l, out) &&
             (forall (k: Z), (0 <= k && k < n) => Znth(k, out, 0) != 0) &&
             __return != 0 &&
             CharArray::full(__return, n + 1, app(out, cons(0, nil))) *
             CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
{
    int n = strlen(s);
    char *out = malloc_char_array(n + 1);
    int full = (n / 3) * 3;
    int i;

    for (i = 0; i < n; i++) {
        if (i < full) {
            if ((i + 1) % 3 == 1) {
                out[i] = s[i + 2];
            } else {
                out[i] = s[i - 1];
            }
        } else {
            out[i] = s[i];
        }
    }
    out[n] = 0;
    return out;
}
