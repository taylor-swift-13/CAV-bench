#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"

/*@ Extern Coq (valid_string : list Z -> Prop)
               (store_string : Z -> list Z -> Assertion)
               (c_string : list Z -> list Z)
               (string_length : list Z -> Z)
               (GlobalStrings : (String -> Z) -> Assertion)
               (p012_first_longest_index : list (list Z) -> Z -> Prop) */
/*@ Import Coq Require Import p012_longest */

int strlen(char *s)
/*@ high_level_spec
    With (str: list Z)
    Require
      valid_string(str) &&
      string_length(str) < INT_MAX &&
      store_string(s, str)
    Ensure
      __return == string_length(str) &&
      store_string(s, str)
*/;

int strlen(char *s)
/*@ low_level_spec
    With strings strings_size i (rows: list (list Z)) (row: list Z)
    Require
      0 <= i &&
      i < strings_size &&
      row == Znth(i, rows, nil) &&
      0 < Zlength(row) &&
      Zlength(row) <= INT_MAX &&
      Znth(Zlength(row) - 1, row, 0) == 0 &&
      (forall (k: Z),
        (0 <= k && k < Zlength(row) - 1) =>
          Znth(k, row, 0) != 0) &&
      data_at(strings + (i * sizeof(char *)), char *, s)
    Ensure
      __return == Zlength(row) - 1 &&
      data_at(strings + (i * sizeof(char *)), char *, s)
*/;

const char* p012_longest(const char** strings, int strings_size)
/*@ With (LitMap: String -> Z) (rows: list (list Z)) (strs: list (list Z))
    Require
      0 <= strings_size &&
      Zlength(rows) == strings_size &&
      Zlength(strs) == strings_size &&
      (forall (k: Z),
        (0 <= k && k < strings_size) =>
          (0 < Zlength(Znth(k, rows, nil)) &&
           Zlength(Znth(k, rows, nil)) <= INT_MAX &&
           Znth(Zlength(Znth(k, rows, nil)) - 1, Znth(k, rows, nil), 0) == 0)) &&
      (forall (k: Z) (j: Z),
        (0 <= k && k < strings_size &&
         0 <= j && j < Zlength(Znth(k, rows, nil)) - 1) =>
          Znth(j, Znth(k, rows, nil), 0) != 0) &&
      (forall (k: Z),
        (0 <= k && k < strings_size) =>
          (valid_string(Znth(k, strs, nil)) &&
           string_length(Znth(k, strs, nil)) < INT_MAX &&
           Znth(k, rows, nil) == c_string(Znth(k, strs, nil)) &&
           Zlength(Znth(k, rows, nil)) == string_length(Znth(k, strs, nil)) + 1)) &&
      GlobalStrings(LitMap) *
      CharPtrArray2::full(strings, strings_size, rows)
    Ensure
      ((strings_size == 0 &&
        __return == LitMap("") &&
        GlobalStrings(LitMap) *
        CharPtrArray2::full(strings, strings_size, rows)) ||
       (exists i row_ptr,
          0 <= i && i < strings_size &&
          p012_first_longest_index(strs, i) &&
          valid_string(Znth(i, strs, nil)) &&
          string_length(Znth(i, strs, nil)) < INT_MAX &&
          Znth(i, rows, nil) == c_string(Znth(i, strs, nil)) &&
          Zlength(Znth(i, rows, nil)) == string_length(Znth(i, strs, nil)) + 1 &&
          __return == row_ptr &&
          GlobalStrings(LitMap) *
          CharPtrArray2::missing_i(strings, strings_size, i, row_ptr, rows) *
          data_at(strings + (i * sizeof(char *)), char *, row_ptr) *
          CharArray::full(row_ptr, Zlength(Znth(i, rows, nil)), Znth(i, rows, nil))))
*/
{
    const char* out = "";
    int best = -1;
    for (int i = 0; i < strings_size; i++) {
        const char* cur = strings[i];
        int len = (int)strlen((char *)cur)
            /*@ where (low_level_spec)
                  strings = strings,
                  strings_size = strings_size,
                  i = i,
                  rows = rows,
                  row = Znth(i, rows, nil)
            */;
        if (len > best) {
            best = len;
            out = cur;
        }
    }
    return out;
}
