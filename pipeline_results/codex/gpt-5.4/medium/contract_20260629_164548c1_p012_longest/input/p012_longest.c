/*
Out of vector of strings, return the longest one. Return the first one in case of multiple
strings of the same length. Return None in case the input vector is empty.
>>> p012_longest({})

>>> p012_longest({"a", "b", "c"})
"a"
>>> p012_longest({"a", "bb", "ccc"})
"ccc"
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (CharPtrArray2::full : Z -> Z -> list (list Z) -> Assertion)
               (CharPtrArray2::missing_i : Z -> Z -> Z -> Z -> list (list Z) -> Assertion)
               (rows_well_formed_12 : list (list Z) -> Z -> Prop)
               (problem_12_spec_none_z : list (list Z) -> Prop)
               (problem_12_spec_some_z : list (list Z) -> Z -> Prop)
               (Znth : {A} -> Z -> list A -> A -> A)
               (Zlength : {A} -> list A -> Z)
*/
/*@ Import Coq Require Import p012_longest */

int strlen(char *s)
/*@ With str
    Require valid_string(str) && string_length(str) < INT_MAX && store_string(s, str)
    Ensure __return == string_length(str) && store_string(s, str)
*/;

const char* p012_longest(const char** strings, int strings_size)
/*@ With rows
    Require
      0 <= strings_size && strings_size < INT_MAX &&
      rows_well_formed_12(rows, strings_size) &&
      CharPtrArray2::full(strings, strings_size, rows)
    Ensure
      (strings_size == 0 &&
       __return == 0 &&
       problem_12_spec_none_z(rows) &&
       CharPtrArray2::full(strings, strings_size, rows)) ||
      (exists best_idx row_ptr,
       0 < strings_size &&
       0 <= best_idx && best_idx < strings_size &&
       __return == row_ptr &&
       problem_12_spec_some_z(rows, best_idx) &&
       CharPtrArray2::missing_i(strings, strings_size, best_idx, row_ptr, rows) *
       data_at(strings + best_idx * sizeof(char *), char *, row_ptr) *
       CharArray::full(row_ptr, Zlength(Znth(best_idx, rows, nil)), Znth(best_idx, rows, nil)))
*/
{
    char *out = 0;
    int best = -1;
    for (int i = 0; i < strings_size; i++) {
        char *cur = (char *)strings[i];
        int len = (int)strlen(cur);
        if (len > best) {
            best = len;
            out = cur;
        }
    }
    return out;
}
