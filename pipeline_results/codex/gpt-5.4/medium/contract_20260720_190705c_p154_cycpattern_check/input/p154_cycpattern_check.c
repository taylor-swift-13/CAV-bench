#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
    (RotationMatchAt : list Z -> list Z -> Z -> Z -> Prop)
    (RotationOccursAtShift : list Z -> list Z -> Z -> Prop)
    (CycpatternCheckSpec : list Z -> list Z -> Prop)
    (RotationMatchAtRet : list Z -> list Z -> Z -> Z -> Z -> Prop)
    (RotationOccursAtShiftRet : list Z -> list Z -> Z -> Z -> Prop)
    (CycpatternCheckRet : list Z -> list Z -> Z -> Prop)
*/

/*@ Import Coq Require Import p154_cycpattern_check */

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int rotation_match_at(char *a, char *b, int pos, int shift, int n, int m)
/*@ With la lb
    Require 0 < m && m <= n && n < INT_MAX &&
            Zlength(la) == n &&
            Zlength(lb) == m &&
            0 <= pos && pos <= n - m &&
            0 <= shift && shift < m &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, la, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < m) => Znth(k, lb, 0) != 0) &&
            CharArray::full(a, n + 1, app(la, cons(0, nil))) *
            CharArray::full(b, m + 1, app(lb, cons(0, nil)))
    Ensure RotationMatchAtRet(la, lb, pos, shift, __return) &&
           CharArray::full(a, n + 1, app(la, cons(0, nil))) *
           CharArray::full(b, m + 1, app(lb, cons(0, nil)))
*/;

int rotation_occurs_at_shift(char *a, char *b, int shift, int n, int m)
/*@ With la lb
    Require 0 < m && m <= n && n < INT_MAX &&
            Zlength(la) == n &&
            Zlength(lb) == m &&
            0 <= shift && shift < m &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, la, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < m) => Znth(k, lb, 0) != 0) &&
            CharArray::full(a, n + 1, app(la, cons(0, nil))) *
            CharArray::full(b, m + 1, app(lb, cons(0, nil)))
    Ensure RotationOccursAtShiftRet(la, lb, shift, __return) &&
           CharArray::full(a, n + 1, app(la, cons(0, nil))) *
           CharArray::full(b, m + 1, app(lb, cons(0, nil)))
*/;

int p154_cycpattern_check(char *a, char *b)
/*@ With la lb n m
    Require 0 <= n && n < INT_MAX &&
            0 <= m && m < INT_MAX &&
            Zlength(la) == n &&
            Zlength(lb) == m &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, la, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < m) => Znth(k, lb, 0) != 0) &&
            CharArray::full(a, n + 1, app(la, cons(0, nil))) *
            CharArray::full(b, m + 1, app(lb, cons(0, nil)))
    Ensure CycpatternCheckRet(la, lb, __return) &&
           CharArray::full(a, n + 1, app(la, cons(0, nil))) *
           CharArray::full(b, m + 1, app(lb, cons(0, nil)))
*/ 
{
    int n0 = strlen(a) /*@ where l = la, n = n */;
    int m0 = strlen(b) /*@ where l = lb, n = m */;

    if (m0 == 0) {
        return 1;
    }
    if (m0 > n0) {
        return 0;
    }

    int found = 0;
    int shift;

    for (shift = 0; shift < m0; shift++) {
        int ok = rotation_occurs_at_shift(a, b, shift, n0, m0)
            /*@ where la = la, lb = lb */;
        if (ok == 1) {
            found = 1;
        }
    }
    return found;
}
