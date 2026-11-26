#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int p066_digitSum(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            90 * n <= INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure exists u,
           Zlength(u) == n &&
           (forall (k: Z),
               (0 <= k && k < n) =>
               (((65 <= Znth(k, l, 0) && Znth(k, l, 0) <= 90) &&
                 Znth(k, u, 0) == Znth(k, l, 0)) ||
                ((Znth(k, l, 0) < 65 || Znth(k, l, 0) > 90) &&
                 Znth(k, u, 0) == 0))) &&
           __return == sum(u) &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
{
    int ret = 0;
    int len = strlen(s);
    int i;

    for (i = 0; i < len; i++) {
        if (s[i] >= 65 && s[i] <= 90) {
            ret = ret + s[i];
        }
    }
    return ret;
}
