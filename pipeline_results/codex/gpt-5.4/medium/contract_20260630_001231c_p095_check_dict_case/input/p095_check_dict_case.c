/*
Given a map, return true if all keys are strings in lower
case || all keys are strings in upper case, else return false.
The function should return false if the given map is empty.
Examples:
p095_check_dict_case({"a", "b"}, 2) -> true.
p095_check_dict_case({"a", "A", "B"}, 3) -> false.
p095_check_dict_case({"a", "8", "a"}, 3) -> false.
p095_check_dict_case({"Name", "Age", "City"}, 3) -> false.
p095_check_dict_case({"STATE", "ZIP"}, 2) -> true.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (CharPtrArray2::full : Z -> Z -> list (list Z) -> Assertion)
               (rows_well_formed_95 : list (list Z) -> Z -> Prop)
               (problem_95_spec_z : list (list Z) -> Z -> Prop)
*/
/*@ Import Coq Require Import p095_check_dict_case */

int p095_check_dict_case(const char** keys, int dict_size)
/*@ With rows
    Require
      0 <= dict_size && dict_size < INT_MAX &&
      rows_well_formed_95(rows, dict_size) &&
      CharPtrArray2::full(keys, dict_size, rows)
    Ensure
      (__return == 0 || __return == 1) &&
      problem_95_spec_z(rows, __return) &&
      CharPtrArray2::full(keys, dict_size, rows)
*/
{
    int islower = 0, isupper = 0;
    if (dict_size == 0) return 0;
    for (int k = 0; k < dict_size; k++) {
        const char* key = keys[k];

        for (int i = 0; key[i] != '\0'; i++) {
            if (key[i] < 65 || (key[i] > 90 && key[i] < 97) || key[i] > 122) return 0;
            if (key[i] >= 65 && key[i] <= 90) isupper = 1;
            if (key[i] >= 97 && key[i] <= 122) islower = 1;
            if (isupper + islower == 2) return 0;
        }
    }
    return 1;
}
