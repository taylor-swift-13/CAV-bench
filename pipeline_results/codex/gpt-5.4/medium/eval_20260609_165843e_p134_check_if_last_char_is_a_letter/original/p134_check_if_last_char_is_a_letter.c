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

int p134_check_if_last_char_is_a_letter(char *txt)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(txt, n + 1, app(l, cons(0, nil)))
    Ensure CharArray::full(txt, n + 1, app(l, cons(0, nil))) &&
           ((__return == 1 &&
             0 < n &&
             (((65 <= Znth(n - 1, l, 0) && Znth(n - 1, l, 0) <= 90) ||
               (97 <= Znth(n - 1, l, 0) && Znth(n - 1, l, 0) <= 122))) &&
             (n == 1 || Znth(n - 2, l, 0) == 32)) ||
            (__return == 0 &&
             !(0 < n &&
               (((65 <= Znth(n - 1, l, 0) && Znth(n - 1, l, 0) <= 90) ||
                 (97 <= Znth(n - 1, l, 0) && Znth(n - 1, l, 0) <= 122))) &&
               (n == 1 || Znth(n - 2, l, 0) == 32))))
*/;

int p134_check_if_last_char_is_a_letter(char *txt)
{
    int n = strlen(txt);
    if (n == 0) return 0;

    int chr = txt[n - 1];
    if (chr < 65) return 0;
    if (chr > 90 && chr < 97) return 0;
    if (chr > 122) return 0;

    if (n == 1) return 1;

    chr = txt[n - 2];
    if (chr == 32) return 1;
    return 0;
}
