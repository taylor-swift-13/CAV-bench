/*
p051_remove_vowels is a function that takes string and returns a new string
without vowels.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_51_spec : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import p051_remove_vowels */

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

char *p051_remove_vowels(char *text)
/*@ With text_l n
    Require 0 <= n && n + 1 < INT_MAX &&
            Zlength(text_l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, text_l, 0) != 0) &&
            CharArray::full(text, n + 1, app(text_l, cons(0, nil)))
    Ensure exists out_l,
             problem_51_spec(text_l, out_l) &&
             Zlength(out_l) <= n &&
             (forall (k: Z), (0 <= k && k < Zlength(out_l)) => Znth(k, out_l, 0) != 0) &&
             __return != 0 &&
             CharArray::full(text, n + 1, app(text_l, cons(0, nil))) *
             CharArray::full(__return, Zlength(out_l) + 1, app(out_l, cons(0, nil)))
*/
{
    int i;
    int j = 0;
    int n = strlen(text) /*@ where l = text_l, n = n */;
    char *out = malloc_char_array(n + 1);

    for (i = 0; i < n; i++) {
        int c = text[i];
        if (c == 65 || c == 69 || c == 73 || c == 79 || c == 85 ||
            c == 97 || c == 101 || c == 105 || c == 111 || c == 117) {
        } else {
            out[j] = c;
            j = j + 1;
        }
    }
    out[j] = 0;
    return out;
}
