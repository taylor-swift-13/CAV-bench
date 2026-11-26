#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (store_all_prefixes : Z -> list Z -> Assertion) */

char **malloc_ptr_array(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure PtrArray::undef_full(__return, n) &&
           (0 < n => __return != 0)
*/;

char *malloc_char_buffer(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure CharArray::undef_full(__return, n) &&
           (0 < n => __return != 0)
*/;

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

char **p014_all_prefixes(char *str, int *out_size)
/*@ With l n old_size
    Require 0 <= n && n < INT_MAX - 1 &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(str, n + 1, app(l, cons(0, nil))) *
            store(out_size, old_size)
    Ensure (0 < n => __return != 0) &&
           store(out_size, n) *
           store_all_prefixes(__return, l) *
           CharArray::full(str, n + 1, app(l, cons(0, nil)))
*/
{
    int len = strlen(str);
    char **out = malloc_ptr_array(len);
    *out_size = len;
    for (int i = 0; i < len; ++i) {
        out[i] = malloc_char_buffer(i + 2);
        for (int j = 0; j <= i; ++j) {
            out[i][j] = str[j];
        }
        out[i][i + 1] = 0;
    }
    return out;
}
