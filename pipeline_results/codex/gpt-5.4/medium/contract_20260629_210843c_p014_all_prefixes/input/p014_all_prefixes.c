#include "verification_stdlib.h"
#include "verification_list.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"

/*@ Import Coq Require Import SimpleC.StdLib.string_lib */

/*@ Extern Coq (store_string : Z -> list Z -> Assertion)
               (all_ascii : list Z -> Prop)
               (valid_string : list Z -> Prop)
               (string_length : list Z -> Z)
*/

int strlen(char *s)
/*@ With str
    Require valid_string(str) &&
            string_length(str) < INT_MAX &&
            store_string(s, str)
    Ensure __return == string_length(str) &&
           store_string(s, str)
*/
;

char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 &&
           PtrArray::undef_full(__return, size)
*/
;

char *malloc_char_array(int n)
/*@ Require 0 < n && n < INT_MAX && emp
    Ensure __return != 0 &&
           CharArray::undef_full(__return, n)
*/
;

char *memcpy(char *dest, char *src, int n)
/*@ With bytes
    Require all_ascii(bytes) &&
            Zlength(bytes) == n &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) *
            CharArray::full(src, n, bytes)
    Ensure __return == dest &&
           CharArray::full(dest, n, bytes) *
           CharArray::full(src, n, bytes)
*/
;

char **p014_all_prefixes(char *str, int *out_size)
/*@ With str0 rows old_size
    Require valid_string(str0) &&
            string_length(str0) + 1 < INT_MAX &&
            store_string(str, str0) *
            store(out_size, int, old_size)
    Ensure __return != 0 &&
           Zlength(rows) == string_length(str0) &&
           (forall (i: Z),
               (0 <= i && i < string_length(str0)) =>
               Znth(i, rows, nil) ==
               app(sublist(0, i + 1, str0), cons(0, nil))) &&
           store(out_size, int, string_length(str0)) *
           CharPtrArray2::full(__return, string_length(str0), rows) *
           store_string(str, str0)
*/
{
    int n = strlen(str);
    char **data = malloc_char_ptr_array(n);

    *out_size = n;
    for (int i = 0; i < n; ++i) {
        data[i] = malloc_char_array(i + 2);
        memcpy(data[i], str, i + 1);
        data[i][i + 1] = 0;
    }

    return data;
}
