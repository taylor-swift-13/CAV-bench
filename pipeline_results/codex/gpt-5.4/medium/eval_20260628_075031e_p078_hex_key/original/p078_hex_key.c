#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (count_prime_hex_digits : list Z -> Z) */
/*@ Extern Coq (hex_digit_string : list Z -> Prop) */

/*@ Import Coq Require Import p078_hex_key */

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int p078_hex_key(char *num)
/*@ With l m
    Require hex_digit_string(l) &&
            0 <= m && m < INT_MAX &&
            Zlength(l) == m &&
            (forall (k: Z), (0 <= k && k < m) => Znth(k, l, 0) != 0) &&
            CharArray::full(num, m + 1, app(l, cons(0, nil)))
    Ensure __return == count_prime_hex_digits(l) &&
           CharArray::full(num, m + 1, app(l, cons(0, nil)))
*/
{
    int out = 0;
    int n = strlen(num);
    int i;

    for (i = 0; i < n; ++i) {
        if (num[i] == '2' || num[i] == '3' || num[i] == '5' ||
            num[i] == '7' || num[i] == 'B' || num[i] == 'D') {
            out = out + 1;
        }
    }
    return out;
}
