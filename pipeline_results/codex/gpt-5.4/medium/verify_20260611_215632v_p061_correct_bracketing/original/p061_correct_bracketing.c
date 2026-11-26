/*
brackets is a string of '(' && ')'.
return true if every opening bracket has a corresponding closing bracket.

>>> p061_correct_bracketing("(")
false
>>> p061_correct_bracketing("()")
true
>>> p061_correct_bracketing("(()())")
true
>>> p061_correct_bracketing(")(()")
false
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (correct_bracketing : list Z -> Prop) */
/*@ Import Coq Require Import p061_correct_bracketing */

int strlen(char *s)
/*@ With l n
    Require
        0 <= n && n < INT_MAX &&
        Zlength(l) == n &&
        (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
        CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure
        __return == n &&
        CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int p061_correct_bracketing(char *brackets)
/*@ With l n
    Require
        0 <= n && n < INT_MAX &&
        Zlength(l) == n &&
        (forall (k: Z),
            (0 <= k && k < n) =>
            (Znth(k, l, 0) == 40 || Znth(k, l, 0) == 41)) &&
        CharArray::full(brackets, n + 1, app(l, cons(0, nil)))
    Ensure
        ((__return == 1 && correct_bracketing(l)) ||
         (__return == 0 && ! correct_bracketing(l))) &&
        CharArray::full(brackets, n + 1, app(l, cons(0, nil)))
*/
{
    int level = 0;
    int n = strlen(brackets);
    int i;

    for (i = 0; i < n; i++) {
        if (brackets[i] == 40) {
            level = level + 1;
        } else if (brackets[i] == 41) {
            level = level - 1;
        }
        if (level < 0) {
            return 0;
        }
    }
    if (level != 0) {
        return 0;
    }
    return 1;
}
