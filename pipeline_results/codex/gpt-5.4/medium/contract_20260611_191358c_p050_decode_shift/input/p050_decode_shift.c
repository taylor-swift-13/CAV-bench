/*
Decode a lowercase Caesar-shifted string by rotating each character back by 5.
*/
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

char *p050_decode_shift(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX - 1 &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) =>
                97 <= Znth(k, l, 0) && Znth(k, l, 0) <= 122) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure exists out,
           __return != 0 &&
           Zlength(out) == n &&
           (forall (k: Z), (0 <= k && k < n) =>
               Znth(k, out, 0) == ((Znth(k, l, 0) + 21 - 97) % 26) + 97 &&
               97 <= Znth(k, out, 0) && Znth(k, out, 0) <= 122) &&
           CharArray::full(__return, n + 1, app(out, cons(0, nil))) *
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
{
    int i;
    int n = strlen(s);
    char *out = malloc_char_array(n + 1);

    for (i = 0; i < n; i++) {
        int w = (s[i] + 21 - 97) % 26 + 97;
        out[i] = w;
    }
    out[n] = 0;
    return out;
}
