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

int p048_is_palindrome(char *text)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(text, n + 1, app(l, cons(0, nil)))
    Ensure ((__return == 1 &&
              (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) == Znth(n - 1 - k, l, 0))) ||
             (__return == 0 &&
              (exists k, 0 <= k && k < n &&
                         Znth(k, l, 0) != Znth(n - 1 - k, l, 0)))) &&
           CharArray::full(text, n + 1, app(l, cons(0, nil)))
*/
{
    int i = 0;
    int j = strlen(text);

    if (j == 0) {
        return 1;
    }

    j = j - 1;

    while (i < j) {
        if (text[i] != text[j]) {
            return 0;
        }
        i = i + 1;
        j = j - 1;
    }
    return 1;
}
