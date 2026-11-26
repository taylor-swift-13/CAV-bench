#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"

/*@ Extern Coq (all_ascii : list Z -> Prop)
               (no_zero : list Z -> Prop)
               (cstring_payload : list Z -> list Z)
               (valid_cstring_bytes : list Z -> Prop)
               (concat_cstring_rows : list (list Z) -> list Z)
*/

int strlen(char *s)
/*@ With bytes
    Require all_ascii(bytes) && no_zero(bytes) &&
            Zlength(bytes) < INT_MAX &&
            CharArray::full(s, Zlength(bytes) + 1, app(bytes, cons(0, nil)))
    Ensure __return == Zlength(bytes) &&
           CharArray::full(s, Zlength(bytes) + 1, app(bytes, cons(0, nil)))
*/;

char *malloc_char_array(int n)
/*@ Require 0 < n && n < INT_MAX && emp
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

char *memcpy(char *dest, char *src, int n)
/*@ With bytes suffix
    Require all_ascii(bytes) && Zlength(bytes) == n &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) *
            CharArray::full(src, n + Zlength(suffix), app(bytes, suffix))
    Ensure __return == dest &&
           CharArray::full(dest, n, bytes) *
           CharArray::full(src, n + Zlength(suffix), app(bytes, suffix))
*/;

char *p028_concatenate(char **strings, int strings_size)
/*@ With rows
    Require 0 <= strings_size && strings_size < INT_MAX &&
            Zlength(rows) == strings_size &&
            (forall (k: Z), (0 <= k && k < strings_size) => valid_cstring_bytes(Znth(k, rows, nil))) &&
            Zlength(concat_cstring_rows(rows)) + 1 < INT_MAX &&
            CharPtrArray2::full(strings, strings_size, rows)
    Ensure __return != 0 &&
           all_ascii(concat_cstring_rows(rows)) &&
           no_zero(concat_cstring_rows(rows)) &&
           CharPtrArray2::full(strings, strings_size, rows) *
           CharArray::full(__return,
                           Zlength(concat_cstring_rows(rows)) + 1,
                           app(concat_cstring_rows(rows), cons(0, nil)))
*/
{
    int total = 1;
    char *out;
    int k = 0;
    int i;

    for (i = 0; i < strings_size; ++i) {
        total += strlen(strings[i]);
    }

    out = malloc_char_array(total);
    if (out == 0) {
        return 0;
    }

    for (i = 0; i < strings_size; ++i) {
        int len = strlen(strings[i]);
        memcpy(out + k, strings[i], len);
        k += len;
    }

    out[k] = '\0';
    return out;
}
