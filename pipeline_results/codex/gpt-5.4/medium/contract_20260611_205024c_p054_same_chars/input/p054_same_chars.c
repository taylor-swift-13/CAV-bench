#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.humaneval.p054_same_chars */

/*@ Extern Coq (strchr_spec : Z -> list Z -> Z -> Z -> Prop)
               (same_chars_result : list Z -> list Z -> Z -> Prop)
*/

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) =>
                (0 < Znth(k, l, 0) && Znth(k, l, 0) <= 127)) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

char *strchr(char *s, int c)
/*@ With l n
    Require 0 <= c && c <= 127 &&
            0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) =>
                (0 < Znth(k, l, 0) && Znth(k, l, 0) <= 127)) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure CharArray::full(s, n + 1, app(l, cons(0, nil))) &&
           strchr_spec(s, l, c, __return)
*/;

int p054_same_chars(char *s0, char *s1)
/*@ With l0 l1 n0 n1
    Require 0 <= n0 && n0 < INT_MAX &&
            0 <= n1 && n1 < INT_MAX &&
            Zlength(l0) == n0 &&
            Zlength(l1) == n1 &&
            (forall (k: Z), (0 <= k && k < n0) =>
                (0 < Znth(k, l0, 0) && Znth(k, l0, 0) <= 127)) &&
            (forall (k: Z), (0 <= k && k < n1) =>
                (0 < Znth(k, l1, 0) && Znth(k, l1, 0) <= 127)) &&
            CharArray::full(s0, n0 + 1, app(l0, cons(0, nil))) *
            CharArray::full(s1, n1 + 1, app(l1, cons(0, nil)))
    Ensure same_chars_result(l0, l1, __return) &&
           CharArray::full(s0, n0 + 1, app(l0, cons(0, nil))) *
           CharArray::full(s1, n1 + 1, app(l1, cons(0, nil)))
*/
{
    int len0 = strlen(s0);
    int len1 = strlen(s1);
    int i;

    for (i = 0; i < len0; i++)
    {
        int chr = s0[i];
        char *found = strchr(s1, chr);
        if (found == 0) {
            return 0;
        }
    }

    for (i = 0; i < len1; i++)
    {
        int chr = s1[i];
        char *found = strchr(s0, chr);
        if (found == 0) {
            return 0;
        }
    }
    return 1;
}
