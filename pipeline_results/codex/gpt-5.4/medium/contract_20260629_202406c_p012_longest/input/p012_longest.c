/*
Out of vector of strings, return the longest one.
Return the first one in case of multiple strings of the same length.
Return the empty string literal when the input vector is empty.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"

/*@ Import Coq Require Import SimpleC.StdLib.string_lib */
/*@ Import Coq Require Import p012_longest */

/*@ Extern Coq (rows_well_formed_12 : list (list Z) -> Z -> Prop)
               (first_longest_index_12 : list (list Z) -> Z -> Prop)
*/

static char p012_longest_empty[1] = {0};

int strlen(char *s)
/*@ With str
    Require valid_string(str) &&
            string_length(str) < INT_MAX &&
            store_string(s, str)
    Ensure __return == string_length(str) &&
           store_string(s, str)
*/
;

const char* p012_longest(const char** strings, int strings_size)
/*@ With rows
    Require 0 <= strings_size && strings_size < INT_MAX &&
            rows_well_formed_12(rows, strings_size) &&
            store_string(p012_longest_empty, nil) *
            CharPtrArray2::full(strings, strings_size, rows)
    Ensure
      rows_well_formed_12(rows, strings_size) &&
      store_string(p012_longest_empty, nil) *
      ((strings_size == 0 &&
        __return == p012_longest_empty &&
        CharPtrArray2::full(strings, strings_size, rows)) ||
       (exists i row_ptr,
          first_longest_index_12(rows, i) &&
          __return == row_ptr &&
          CharPtrArray2::missing_i(strings, strings_size, i, row_ptr, rows) *
          data_at(strings + (i * sizeof(char *)), char *, row_ptr) *
          CharArray::full(row_ptr, Zlength(Znth(i, rows, nil)), Znth(i, rows, nil))))
*/
{
    const char* out = p012_longest_empty;
    int best = -1;
    for (int i = 0; i < strings_size; i++) {
        int len = (int)strlen((char *)strings[i]);
        if (len > best) {
            best = len;
            out = strings[i];
        }
    }
    return out;
}
