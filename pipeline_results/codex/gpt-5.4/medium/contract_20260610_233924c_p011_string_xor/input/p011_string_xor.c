/*
Input are two strings a && b consisting only of 1s && 0s.
Perform binary XOR on these inputs && return result also as a string.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import p011_string_xor */

/*@ Extern Coq (is_bit_char : Z -> Prop)
               (xor_char : Z -> Z -> Z)
               (string_xor_result : list Z -> list Z -> list Z -> Prop)
 */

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

char *p011_string_xor(char *a, char *b)
/*@ With la lb na nb
    Require 0 <= na && na < INT_MAX - 1 &&
            0 <= nb && nb < INT_MAX - 1 &&
            Zlength(la) == na &&
            Zlength(lb) == nb &&
            (forall (k: Z), (0 <= k && k < na) => Znth(k, la, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < nb) => Znth(k, lb, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < na) => is_bit_char(Znth(k, la, 0))) &&
            (forall (k: Z), (0 <= k && k < nb) => is_bit_char(Znth(k, lb, 0))) &&
            CharArray::full(a, na + 1, app(la, cons(0, nil))) *
            CharArray::full(b, nb + 1, app(lb, cons(0, nil)))
    Ensure exists out,
             __return != 0 &&
             string_xor_result(la, lb, out) &&
             (forall (k: Z), (0 <= k && k < Zlength(out)) => Znth(k, out, 0) != 0) &&
             CharArray::full(__return, Zlength(out) + 1, app(out, cons(0, nil))) *
             CharArray::full(a, na + 1, app(la, cons(0, nil))) *
             CharArray::full(b, nb + 1, app(lb, cons(0, nil)))
*/
{
    int i;
    int n1 = strlen(a);
    int n2 = strlen(b);
    int n;
    if (n1 < n2) {
        n = n1;
    } else {
        n = n2;
    }

    char *output = malloc_char_array(n + 1);

    for (i = 0; i < n; i++) {
        if (a[i] == b[i]) {
            output[i] = 48;
        } else {
            output[i] = 49;
        }
    }
    output[n] = 0;
    return output;
}
