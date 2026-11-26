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

int p080_is_happy(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure 0 <= __return && __return <= 1 &&
           ((__return == 1) =>
             3 <= n &&
             (forall (i: Z), (2 <= i && i < n) =>
               Znth(i, l, 0) != Znth(i - 1, l, 0) &&
               Znth(i, l, 0) != Znth(i - 2, l, 0) &&
               Znth(i - 1, l, 0) != Znth(i - 2, l, 0))) &&
           ((3 <= n &&
             (forall (i: Z), (2 <= i && i < n) =>
               Znth(i, l, 0) != Znth(i - 1, l, 0) &&
               Znth(i, l, 0) != Znth(i - 2, l, 0) &&
               Znth(i - 1, l, 0) != Znth(i - 2, l, 0))) =>
             __return == 1) &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
{
    int n = strlen(s);
    int i;
    if (n < 3) {
        return 0;
    }
    if (s[0] == s[1]) {
        return 0;
    }

    for (i = 2; i < n; i++) {
        if (s[i] == s[i - 1]) {
            return 0;
        }
        if (s[i] == s[i - 2]) {
            return 0;
        }
    }
    return 1;
}
