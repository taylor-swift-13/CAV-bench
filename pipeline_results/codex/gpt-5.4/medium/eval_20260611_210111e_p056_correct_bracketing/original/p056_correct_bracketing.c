#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (CorrectBracketing : list Z -> Prop) */
/*@ Extern Coq (IncorrectBracketing : list Z -> Prop) */
/*@ Import Coq Require Import p056_correct_bracketing */

int strlen(char *s)
/*@ With (l : list Z) len
    Require 0 <= len && len < INT_MAX &&
            Zlength(l) == len &&
            (forall (k: Z), (0 <= k && k < len) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, len + 1, app(l, cons(0, nil)))
    Ensure __return == len &&
           0 <= len && len < INT_MAX &&
           Zlength(l) == len &&
           (forall (k: Z), (0 <= k && k < len) => Znth(k, l, 0) != 0) &&
           CharArray::full(s, len + 1, app(l, cons(0, nil)))
*/;

int p056_correct_bracketing(char *brackets)
/*@ With (l : list Z) len
    Require 0 <= len && len < INT_MAX &&
            Zlength(l) == len &&
            (forall (k: Z), (0 <= k && k < len) => Znth(k, l, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < len) =>
                (Znth(k, l, 0) == 60 || Znth(k, l, 0) == 62)) &&
            CharArray::full(brackets, len + 1, app(l, cons(0, nil)))
    Ensure ((__return == 1 && CorrectBracketing(l)) ||
            (__return == 0 && IncorrectBracketing(l))) &&
           0 <= len && len < INT_MAX &&
           Zlength(l) == len &&
           (forall (k: Z), (0 <= k && k < len) => Znth(k, l, 0) != 0) &&
           (forall (k: Z), (0 <= k && k < len) =>
               (Znth(k, l, 0) == 60 || Znth(k, l, 0) == 62)) &&
           CharArray::full(brackets, len + 1, app(l, cons(0, nil)))
*/
{
    int level = 0;
    int n = strlen(brackets);
    int i;

    for (i = 0; i < n; i++) {
        if (brackets[i] == 60) {
            level = level + 1;
        } else if (brackets[i] == 62) {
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
