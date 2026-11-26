#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    char **data;
    int size;
} StrArray;

/*@ Extern Coq
      (store_string_ptr_array : Z -> list Z -> list (list Z) -> Assertion)
      (filter_by_substring_result :
          list Z -> list (list Z) -> list Z -> list Z -> list (list Z) -> Prop)
      (strstr_result : list Z -> list Z -> Z -> Z -> Prop)
 */

char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && PtrArray::undef_full(__return, size)
*/;

char *strstr(char *s1, char *s2)
/*@ With str1 str2
    Require valid_string(str1) && valid_string(str2) &&
            string_length(str1) < INT_MAX && string_length(str2) < INT_MAX &&
            store_string(s1, str1) * store_string(s2, str2)
    Ensure strstr_result(str1, str2, __return, s1) &&
           store_string(s1, str1) * store_string(s2, str2)
*/;

void p007_filter_by_substring(char **strings, int strings_size, char *substring, StrArray *out)
/*@ With in_ptrs in_strs sub old_data old_size
    Require 0 <= strings_size && strings_size < INT_MAX &&
            Zlength(in_ptrs) == strings_size &&
            out != 0 &&
            string_length(sub) < INT_MAX &&
            store_string_ptr_array(strings, in_ptrs, in_strs) *
            store_string(substring, sub) *
            store(&(out -> data), old_data) *
            store(&(out -> size), old_size)
    Ensure exists out_data out_ptrs out_strs,
            out_data != 0 &&
            Zlength(out_ptrs) == Zlength(out_strs) &&
            0 <= Zlength(out_ptrs) && Zlength(out_ptrs) <= strings_size &&
            filter_by_substring_result(in_ptrs, in_strs, sub, out_ptrs, out_strs) &&
            store_string_ptr_array(strings, in_ptrs, in_strs) *
            store_string(substring, sub) *
            store(&(out -> data), out_data) *
            store(&(out -> size), Zlength(out_ptrs)) *
            PtrArray::full(out_data, Zlength(out_ptrs), out_ptrs) *
            PtrArray::undef_seg(out_data, Zlength(out_ptrs), strings_size)
*/
{
    char **out_data = malloc_char_ptr_array(strings_size);
    int out_size = 0;
    out->data = out_data;
    for (int i = 0; i < strings_size; ++i) {
        if (strstr(strings[i], substring) != ((char *)0)) {
            out_data[out_size] = strings[i];
            out_size = out_size + 1;
        }
    }
    out->size = out_size;
}
