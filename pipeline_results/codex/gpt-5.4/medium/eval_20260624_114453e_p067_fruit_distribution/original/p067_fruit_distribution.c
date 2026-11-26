#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
    (FruitDistributionInput : list Z -> Z -> Z -> Prop)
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

int p067_fruit_distribution(char *s, int total)
/*@ With chars n apples oranges
    Require 0 <= n && n < INT_MAX &&
            Zlength(chars) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, chars, 0) != 0) &&
            FruitDistributionInput(chars, apples, oranges) &&
            0 <= apples && apples <= INT_MAX &&
            0 <= oranges && oranges <= INT_MAX &&
            INT_MIN <= total - apples &&
            total - apples <= INT_MAX &&
            INT_MIN <= total - apples - oranges &&
            total - apples - oranges <= INT_MAX &&
            CharArray::full(s, n + 1, app(chars, cons(0, nil)))
    Ensure __return == total - apples - oranges &&
           CharArray::full(s, n + 1, app(chars, cons(0, nil)))
*/
{
    int num1 = -1;
    int num2 = -1;
    int cur = -1;
    int i;
    int slen = strlen(s);

    for (i = 0; i < slen; i++) {
        int chr = s[i];
        if (chr >= 48 && chr <= 57) {
            if (cur < 0) {
                cur = 0;
            }
            cur = cur * 10 + (chr - 48);
        } else if (cur >= 0) {
            if (num1 < 0) {
                num1 = cur;
            } else if (num2 < 0) {
                num2 = cur;
            }
            cur = -1;
        }
    }

    if (cur >= 0) {
        if (num1 < 0) {
            num1 = cur;
        } else if (num2 < 0) {
            num2 = cur;
        }
    }

    if (num1 < 0) {
        num1 = 0;
    }
    if (num2 < 0) {
        num2 = 0;
    }
    return total - num1 - num2;
}
