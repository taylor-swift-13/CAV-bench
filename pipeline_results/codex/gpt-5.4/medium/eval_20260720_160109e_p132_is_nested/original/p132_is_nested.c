#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.humaneval.p132_is_nested */

/*@ Extern Coq
    (NestedBracketSubsequence : list Z -> Prop)
    (NestedBracketResult : list Z -> Z -> Prop)
*/

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int p132_is_nested(char *str)
/*@ With str_chars n
    Require 0 <= n && n < INT_MAX &&
            Zlength(str_chars) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, str_chars, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < n) =>
                (Znth(k, str_chars, 0) == 91 || Znth(k, str_chars, 0) == 93)) &&
            CharArray::full(str, n + 1, app(str_chars, cons(0, nil)))
    Ensure NestedBracketResult(str_chars, __return) &&
           CharArray::full(str, n + 1, app(str_chars, cons(0, nil)))
*/
{
    int state = 0;
    int i;
    int n = strlen(str);

    for (i = 0; i < n; i++) {
        int chr = str[i];
        if (state == 0) {
            if (chr == 91) {
                state = 1;
            }
        } else if (state == 1) {
            if (chr == 91) {
                state = 2;
            }
        } else if (state == 2) {
            if (chr == 93) {
                state = 3;
            }
        } else if (state == 3) {
            if (chr == 93) {
                state = 4;
            }
        }
    }
    if (state == 4) {
        return 1;
    }
    return 0;
}
