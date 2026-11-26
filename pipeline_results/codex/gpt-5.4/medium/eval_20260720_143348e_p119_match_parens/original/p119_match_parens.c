#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
    (ParenCode : Z -> Prop)
    (ParenString : list Z -> Prop)
    (GoodParenString : list Z -> Prop)
    (MatchParensResult : list Z -> list Z -> Prop)
    (MatchParensReturn : list Z -> list Z -> Z -> Prop)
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

int p119_match_parens(char *s1, char *s2)
/*@ With s1_chars s2_chars n1 n2
    Require 0 <= n1 && n1 < INT_MAX &&
            0 <= n2 && n2 < INT_MAX &&
            n1 + n2 <= INT_MAX &&
            Zlength(s1_chars) == n1 &&
            Zlength(s2_chars) == n2 &&
            (forall (k: Z), (0 <= k && k < n1) => Znth(k, s1_chars, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < n2) => Znth(k, s2_chars, 0) != 0) &&
            ParenString(s1_chars) &&
            ParenString(s2_chars) &&
            CharArray::full(s1, n1 + 1, app(s1_chars, cons(0, nil))) *
            CharArray::full(s2, n2 + 1, app(s2_chars, cons(0, nil)))
    Ensure MatchParensReturn(s1_chars, s2_chars, __return) &&
           CharArray::full(s1, n1 + 1, app(s1_chars, cons(0, nil))) *
           CharArray::full(s2, n2 + 1, app(s2_chars, cons(0, nil)))
*/
{
    int i;
    int count = 0;
    int can = 1;
    int n1 = strlen(s1) /*@ where l = s1_chars, n = n1 */;
    int n2 = strlen(s2) /*@ where l = s2_chars, n = n2 */;

    for (i = 0; i < n1; i++) {
        if (s1[i] == 40) {
            count += 1;
        } else if (s1[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }

    for (i = 0; i < n2; i++) {
        if (s2[i] == 40) {
            count += 1;
        } else if (s2[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }

    if (count != 0) return 0;
    if (can == 1) return 1;

    count = 0;
    can = 1;

    for (i = 0; i < n2; i++) {
        if (s2[i] == 40) {
            count += 1;
        } else if (s2[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }

    for (i = 0; i < n1; i++) {
        if (s1[i] == 40) {
            count += 1;
        } else if (s1[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }

    if (can == 1) return 1;
    return 0;
}
