/*
Given a string s, count the number of uppercase vowels in even indices.

For example:
p098_count_upper("aBCdEf") returns 1
p098_count_upper("abcdefg") returns 0
p098_count_upper("dBBE") returns 0
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (p098_is_upper_vowel : Z -> bool) */
/*@ Extern Coq (p098_count_upper_even_aux : Z -> list Z -> Z) */
/*@ Extern Coq (p098_count_upper_spec : list Z -> Z) */
/*@ Import Coq Require Import p098_count_upper */

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int p098_count_upper(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == p098_count_upper_spec(l) &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
{
    int n = strlen(s);
    int count = 0;
    int i;

    for (i = 0; i < n; i++) {
        if (i % 2 == 0) {
            if (s[i] == 65 || s[i] == 69 || s[i] == 73 ||
                s[i] == 79 || s[i] == 85) {
                count = count + 1;
            }
        }
    }
    return count;
}
