/*
Filter an input vector of strings only for ones that contain given substring.
Examples:
p007_filter_by_substring({}, 0, "a", &out_size) -> {} with out_size == 0.
p007_filter_by_substring({"abc", "bacd", "cde", "vector"}, 4, "a", &out_size)
  -> {"abc", "bacd", "vector"} with out_size == 3.
*/

#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"

/*@ Import Coq Require Import p007_filter_by_substring */

/*@ Extern Coq (valid_string : list Z -> Prop)
               (c_string : list Z -> list Z)
               (string_length : list Z -> Z)
               (strstr_result : list Z -> list Z -> Z -> Z -> Prop)
               (rows_well_formed_7 : list (list Z) -> Z -> Prop)
               (filtered_rows_spec_z_7 : list (list Z) -> list Z -> list (list Z) -> Prop)
*/

int strlen(char *s)
/*@ With str0
    Require valid_string(str0) &&
            Zlength(str0) == string_length(str0) &&
            (forall (k: Z), (0 <= k && k < string_length(str0)) => Znth(k, str0, 0) != 0) &&
            string_length(str0) + 1 < INT_MAX &&
            CharArray::full(s, string_length(str0) + 1, c_string(str0))
    Ensure __return == string_length(str0) &&
           CharArray::full(s, string_length(str0) + 1, c_string(str0))
*/
;

char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && PtrArray::undef_full(__return, size)
*/
;

char *malloc_char_array(int n)
/*@ Require 0 < n && n < INT_MAX && emp
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/
;

char *strcpy(char *dest, char *src)
/*@ With src_str
    Require valid_string(src_str) &&
            Zlength(src_str) == string_length(src_str) &&
            (forall (k: Z), (0 <= k && k < string_length(src_str)) => Znth(k, src_str, 0) != 0) &&
            string_length(src_str) + 1 < INT_MAX &&
            CharArray::undef_full(dest, string_length(src_str) + 1) *
            CharArray::full(src, string_length(src_str) + 1, c_string(src_str))
    Ensure __return == dest &&
           CharArray::full(dest, string_length(src_str) + 1, c_string(src_str)) *
           CharArray::full(src, string_length(src_str) + 1, c_string(src_str))
*/
;

char *strstr(char *s1, char *s2)
/*@ With str1 str2
    Require valid_string(str1) &&
            valid_string(str2) &&
            Zlength(str1) == string_length(str1) &&
            Zlength(str2) == string_length(str2) &&
            (forall (k: Z), (0 <= k && k < string_length(str1)) => Znth(k, str1, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < string_length(str2)) => Znth(k, str2, 0) != 0) &&
            string_length(str1) + 1 < INT_MAX &&
            string_length(str2) + 1 < INT_MAX &&
            CharArray::full(s1, string_length(str1) + 1, c_string(str1)) *
            CharArray::full(s2, string_length(str2) + 1, c_string(str2))
    Ensure strstr_result(str1, str2, __return, s1) &&
           CharArray::full(s1, string_length(str1) + 1, c_string(str1)) *
           CharArray::full(s2, string_length(str2) + 1, c_string(str2))
*/
;

char **p007_filter_by_substring(char **strings, int strings_size, const char *substring, int *out_size)
/*@ With rows sub0 ret_size out_rows
    Require 0 <= strings_size && strings_size < INT_MAX &&
            rows_well_formed_7(rows, strings_size) &&
            valid_string(sub0) &&
            Zlength(sub0) == string_length(sub0) &&
            (forall (k: Z), (0 <= k && k < string_length(sub0)) => Znth(k, sub0, 0) != 0) &&
            string_length(sub0) + 1 < INT_MAX &&
            has_int_permission(out_size) *
            CharPtrArray2::full(strings, strings_size, rows) *
            CharArray::full(substring, string_length(sub0) + 1, c_string(sub0))
    Ensure __return != 0 &&
           0 <= ret_size && ret_size <= strings_size &&
           *out_size == ret_size &&
           Zlength(out_rows) == ret_size &&
           filtered_rows_spec_z_7(rows, sub0, out_rows) &&
           CharPtrArray2::full(strings, strings_size, rows) *
           CharPtrArray2::full(__return, ret_size, out_rows) *
           PtrArray::undef_seg(__return, ret_size, strings_size) *
           CharArray::full(substring, string_length(sub0) + 1, c_string(sub0))
*/
{
    char **out = malloc_char_ptr_array(strings_size);
    int out_n = 0;
    for (int i = 0; i < strings_size; i++) {
        if (strstr(strings[i], (char *)substring) != 0) {
            int len = strlen(strings[i]);
            char *copy = malloc_char_array(len + 1);
            strcpy(copy, strings[i]);
            out[out_n] = copy;
            out_n = out_n + 1;
        }
    }
    *out_size = out_n;
    return out;
}
