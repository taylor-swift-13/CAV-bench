#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (PtrArray::undef_full : Z -> Z -> Assertion)
               (valid_string : list Z -> Prop)
               (string_length : list Z -> Z)
               (store_string : Z -> list Z -> Assertion)
               (string_rows_wf : list (list Z) -> Prop)
               (filter_by_prefix_rows_result : list (list Z) -> list Z -> list (list Z) -> Prop)
               (filter_by_prefix_result : list Z -> list (list Z) -> list Z -> list Z -> list (list Z) -> Prop)
               (filter_by_prefix_wrapper_result : {A} -> A -> list Z -> list (list Z) -> list Z -> Prop)
               (string_ptr_array : Z -> list Z -> list (list Z) -> Assertion)
               (strncmp_result : list Z -> list Z -> Z -> Z -> Prop)
*/

typedef struct {
    char **data;
    int size;
} StrArray;

int strlen(char *s)
/*@ With str
    Require valid_string(str) && string_length(str) < INT_MAX && store_string(s, str)
    Ensure __return == string_length(str) && store_string(s, str)
*/;

int strncmp(char *s1, char *s2, int n)
/*@ With str1 str2
    Require valid_string(str1) && valid_string(str2) &&
            0 <= n && n < INT_MAX &&
            string_length(str1) < INT_MAX && string_length(str2) < INT_MAX &&
            store_string(s1, str1) * store_string(s2, str2)
    Ensure strncmp_result(str1, str2, n, __return) &&
           store_string(s1, str1) * store_string(s2, str2)
*/;

char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && PtrArray::undef_full(__return, size)
*/;

void p029_filter_by_prefix_core(
    char **strings, int strings_size, const char *prefix, char ***out_data, int *out_size)
/*@ With ptrs rows prefix_str
    Require 0 <= strings_size && strings_size < INT_MAX &&
            Zlength(ptrs) == strings_size &&
            Zlength(rows) == strings_size &&
            string_rows_wf(rows) &&
            valid_string(prefix_str) &&
            string_length(prefix_str) < INT_MAX &&
            string_ptr_array(strings, ptrs, rows) *
            store_string(prefix, prefix_str) *
            has_permission(out_data) *
            has_permission(out_size)
    Ensure exists out_buf out_ptrs out_rows,
            out_buf != 0 &&
            Zlength(out_ptrs) == Zlength(out_rows) &&
            0 <= Zlength(out_rows) && Zlength(out_rows) <= strings_size &&
            filter_by_prefix_result(ptrs, rows, prefix_str, out_ptrs, out_rows) &&
            string_ptr_array(strings, ptrs, rows) *
            store_string(prefix, prefix_str) *
            data_at(out_data, char **, out_buf) *
            data_at(out_size, int, Zlength(out_rows)) *
            PtrArray::full(out_buf, Zlength(out_ptrs), out_ptrs)
*/;

StrArray p029_filter_by_prefix(char **strings, int strings_size, const char *prefix)
/*@ With ptrs rows prefix_str
    Require 0 <= strings_size && strings_size < INT_MAX &&
            Zlength(ptrs) == strings_size &&
            Zlength(rows) == strings_size &&
            string_rows_wf(rows) &&
            valid_string(prefix_str) &&
            string_length(prefix_str) < INT_MAX &&
            string_ptr_array(strings, ptrs, rows) *
            store_string(prefix, prefix_str)
    Ensure filter_by_prefix_wrapper_result(__return, ptrs, rows, prefix_str) &&
            string_ptr_array(strings, ptrs, rows) *
            store_string(prefix, prefix_str)
*/
{
    StrArray out;

    p029_filter_by_prefix_core(strings, strings_size, prefix, &out.data, &out.size);
    return out;
}

void p029_filter_by_prefix_core(
    char **strings, int strings_size, const char *prefix, char ***out_data, int *out_size)
/*@ With ptrs rows prefix_str
    Require 0 <= strings_size && strings_size < INT_MAX &&
            Zlength(ptrs) == strings_size &&
            Zlength(rows) == strings_size &&
            string_rows_wf(rows) &&
            valid_string(prefix_str) &&
            string_length(prefix_str) < INT_MAX &&
            string_ptr_array(strings, ptrs, rows) *
            store_string(prefix, prefix_str) *
            has_permission(out_data) *
            has_permission(out_size)
    Ensure exists out_buf out_ptrs out_rows,
            out_buf != 0 &&
            Zlength(out_ptrs) == Zlength(out_rows) &&
            0 <= Zlength(out_rows) && Zlength(out_rows) <= strings_size &&
            filter_by_prefix_result(ptrs, rows, prefix_str, out_ptrs, out_rows) &&
            string_ptr_array(strings, ptrs, rows) *
            store_string(prefix, prefix_str) *
            data_at(out_data, char **, out_buf) *
            data_at(out_size, int, Zlength(out_rows)) *
            PtrArray::full(out_buf, Zlength(out_ptrs), out_ptrs)
*/
{
    StrArray out;
    int plen = strlen((char *)prefix);

    out.size = 0;
    out.data = malloc_char_ptr_array(strings_size);
    for (int i = 0; i < strings_size; i++) {
        if (strncmp(strings[i], (char *)prefix, plen) == 0) {
            out.data[out.size] = strings[i];
            out.size++;
        }
    }
    *out_data = out.data;
    *out_size = out.size;
}
