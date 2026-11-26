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

int p082_prime_length(char *str)
/*@ With l len
    Require 0 <= len && len < INT_MAX &&
            Zlength(l) == len &&
            (forall (k: Z), (0 <= k && k < len) => Znth(k, l, 0) != 0) &&
            CharArray::full(str, len + 1, app(l, cons(0, nil)))
    Ensure ((__return == 1 =>
              2 <= len &&
              (forall (d: Z), (2 <= d && d * d <= len) => len % d != 0)) &&
            (__return == 0 =>
              (len < 2 ||
               exists d, 2 <= d && d * d <= len && len % d == 0))) &&
           CharArray::full(str, len + 1, app(l, cons(0, nil)))
*/
{
    int i;
    int n = strlen(str);
    if (n < 2) return 0;

    for (i = 2; i <= n / i; i++) {
        if (n % i == 0) return 0;
    }
    return 1;
}
