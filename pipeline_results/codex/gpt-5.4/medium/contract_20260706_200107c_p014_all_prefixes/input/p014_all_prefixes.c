#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (all_prefixes : list Z -> list (list Z))
               (PrefixRows : Z -> Z -> list (list Z) -> Assertion)
*/

int strlen(char *s)
/*@ With s_chars
    Require Zlength(s_chars) < INT_MAX &&
            (forall (k: Z), (0 <= k && k < Zlength(s_chars)) => Znth(k, s_chars, 0) != 0) &&
            CharArray::full(s, Zlength(s_chars) + 1, app(s_chars, cons(0, nil)))
    Ensure __return == Zlength(s_chars) &&
           CharArray::full(s, Zlength(s_chars) + 1, app(s_chars, cons(0, nil)))
*/;

char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && PtrArray::undef_full(__return, size)
*/;

char *malloc_char_array(int n)
/*@ Require 0 < n && n < INT_MAX && emp
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

char *memcpy(char *dest, char *src, int n)
/*@ With bytes
    Require all_ascii(bytes) && Zlength(bytes) == n &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) * CharArray::seg(src, 0, n, bytes)
    Ensure __return == dest &&
           CharArray::full(dest, n, bytes) * CharArray::seg(src, 0, n, bytes)
*/;

char **p014_all_prefixes(char *str, int *returnSize)
/*@ With chars
    Require all_ascii(chars) &&
            Zlength(chars) + 1 < INT_MAX &&
            (forall (k: Z), (0 <= k && k < Zlength(chars)) => Znth(k, chars, 0) != 0) &&
            CharArray::full(str, Zlength(chars) + 1, app(chars, cons(0, nil))) *
            has_int_permission(returnSize)
    Ensure __return != 0 &&
           *returnSize == Zlength(chars) &&
           PrefixRows(__return, Zlength(chars), all_prefixes(chars)) *
           CharArray::full(str, Zlength(chars) + 1, app(chars, cons(0, nil)))
*/
{
    int n;
    int i;
    char **out;

    n = strlen(str) /*@ where s_chars = chars */;
    *returnSize = n;
    out = malloc_char_ptr_array(n);
    for (i = 0; i < n; i++)
    {
        char *prefix;

        prefix = malloc_char_array(i + 2);
        memcpy(prefix, str, i + 1) /*@ where bytes = sublist(0, i + 1, chars) */;
        prefix[i + 1] = '\0';
        out[i] = prefix;
    }
    return out;
}
