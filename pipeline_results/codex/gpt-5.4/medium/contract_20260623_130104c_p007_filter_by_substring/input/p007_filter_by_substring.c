#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (store_string : Z -> list Z -> Assertion)
               (StringPool : list Z -> list (list Z) -> Assertion)
               (ContainsSubstring : list Z -> list Z -> Prop)
               (NotContainsSubstring : list Z -> list Z -> Prop)
               (FilteredPtrsBySubstring : list Z -> list (list Z) -> list Z -> list Z -> Prop)
 */

struct StrArray {
    char **data;
    int size;
};

char **malloc_ptr_array(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           (exists slots,
             Zlength(slots) == n &&
             PtrArray::full(__return, n, slots))
*/
;

char *strstr(char *haystack, char *needle)
/*@ With hs nd
    Require store_string(haystack, hs) *
            store_string(needle, nd)
    Ensure ((__return == 0 &&
             NotContainsSubstring(hs, nd)) ||
            (__return != 0 &&
             ContainsSubstring(hs, nd))) &&
           store_string(haystack, hs) *
           store_string(needle, nd)
*/
;

struct StrArray p007_filter_by_substring(char **strings, int strings_size, char *substring)
/*@ With ptrs strs sub
    Require 0 <= strings_size &&
            strings_size < INT_MAX &&
            Zlength(ptrs) == strings_size &&
            Zlength(strs) == strings_size &&
            PtrArray::full(strings, strings_size, ptrs) *
            StringPool(ptrs, strs) *
            store_string(substring, sub)
    Ensure (__return.data == 0 &&
            __return.size == 0 &&
            PtrArray::full(strings, strings_size, ptrs) *
            StringPool(ptrs, strs) *
            store_string(substring, sub)) ||
           (exists out_ptrs,
             0 <= __return.size &&
             __return.size <= strings_size &&
             Zlength(out_ptrs) == __return.size &&
             FilteredPtrsBySubstring(ptrs, strs, sub, out_ptrs) &&
             PtrArray::full(__return.data, __return.size, out_ptrs) *
             PtrArray::full(strings, strings_size, ptrs) *
             StringPool(ptrs, strs) *
             store_string(substring, sub))
*/
{
    struct StrArray out;
    int i;

    out.size = 0;
    out.data = malloc_ptr_array(strings_size);
    if (out.data == (void *)0) {
        return out;
    }

    for (i = 0; i < strings_size; i++) {
        if (strstr(strings[i], substring) != (void *)0) {
            out.data[out.size++] = strings[i];
        }
    }

    return out;
}
