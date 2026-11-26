#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
    (FractionString : list Z -> Z -> Z -> Prop)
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

int p144_simplify(char *x, char *n)
/*@ With x_chars n_chars x_len n_len a b c d
    Require 0 <= x_len && x_len < INT_MAX &&
            0 <= n_len && n_len < INT_MAX &&
            Zlength(x_chars) == x_len &&
            Zlength(n_chars) == n_len &&
            (forall (k: Z), (0 <= k && k < x_len) => Znth(k, x_chars, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < n_len) => Znth(k, n_chars, 0) != 0) &&
            FractionString(x_chars, a, b) &&
            FractionString(n_chars, c, d) &&
            a <= INT_MAX && b <= INT_MAX &&
            c <= INT_MAX && d <= INT_MAX &&
            a * c <= INT_MAX &&
            b * d <= INT_MAX &&
            CharArray::full(x, x_len + 1, app(x_chars, cons(0, nil))) *
            CharArray::full(n, n_len + 1, app(n_chars, cons(0, nil)))
    Ensure ((__return == 1 && (a * c) % (b * d) == 0) ||
            (__return == 0 && (a * c) % (b * d) != 0)) &&
           CharArray::full(x, x_len + 1, app(x_chars, cons(0, nil))) *
           CharArray::full(n, n_len + 1, app(n_chars, cons(0, nil)))
*/
{
    int a = 0;
    int b = 0;
    int c = 0;
    int d = 0;
    int i;

    int x_len = strlen(x);

    for (i = 0; x[i] != 47; i++) {
        a = a * 10 + (x[i] - 48);
    }

    i = i + 1;

    for (; i < x_len; i++) {
        b = b * 10 + (x[i] - 48);
    }

    int n_len = strlen(n);

    for (i = 0; n[i] != 47; i++) {
        c = c * 10 + (n[i] - 48);
    }

    i = i + 1;

    for (; i < n_len; i++) {
        d = d * 10 + (n[i] - 48);
    }

    int product_num = a * c;
    int product_den = b * d;
    if (product_num % product_den == 0) return 1;
    return 0;
}
