#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"
#include "string.h"

/*@ Extern Coq (total_chars_74 : list (list Z) -> Z) */
/*@ Import Coq Require Import p074_total_match */

typedef struct {
    const char **data;
    int size;
} StrArray;

StrArray p074_total_match(const char **lst1, int lst1_size, const char **lst2, int lst2_size)
/*@ With rows1 strs1 rows2 strs2
    Require
      0 <= lst1_size && 0 <= lst2_size &&
      Zlength(rows1) == lst1_size &&
      Zlength(strs1) == lst1_size &&
      Zlength(rows2) == lst2_size &&
      Zlength(strs2) == lst2_size &&
      (forall (k: Z),
        (0 <= k && k < lst1_size) =>
          (valid_string(Znth(k, strs1, nil)) &&
           string_length(Znth(k, strs1, nil)) < INT_MAX &&
           Znth(k, rows1, nil) == c_string(Znth(k, strs1, nil)) &&
           Zlength(Znth(k, rows1, nil)) == string_length(Znth(k, strs1, nil)) + 1)) &&
      (forall (k: Z),
        (0 <= k && k < lst2_size) =>
          (valid_string(Znth(k, strs2, nil)) &&
           string_length(Znth(k, strs2, nil)) < INT_MAX &&
           Znth(k, rows2, nil) == c_string(Znth(k, strs2, nil)) &&
           Zlength(Znth(k, rows2, nil)) == string_length(Znth(k, strs2, nil)) + 1)) &&
      0 <= total_chars_74(strs1) && total_chars_74(strs1) <= INT_MAX &&
      0 <= total_chars_74(strs2) && total_chars_74(strs2) <= INT_MAX &&
      CharPtrArray2::full(lst1, lst1_size, rows1) *
      CharPtrArray2::full(lst2, lst2_size, rows2)
    Ensure
      ((total_chars_74(strs1) <= total_chars_74(strs2) &&
        __return.data == lst1 &&
        __return.size == lst1_size) ||
       (total_chars_74(strs2) < total_chars_74(strs1) &&
        __return.data == lst2 &&
        __return.size == lst2_size)) &&
      CharPtrArray2::full(lst1, lst1_size, rows1) *
      CharPtrArray2::full(lst2, lst2_size, rows2)
*/
{
    int num1, num2, i;
    StrArray out;
    char *cur;

    num1 = 0;
    num2 = 0;
    for (i = 0; i < lst1_size; i++) {
        cur = (char *)lst1[i];
        num1 += (int)strlen(cur);
    }
    for (i = 0; i < lst2_size; i++) {
        cur = (char *)lst2[i];
        num2 += (int)strlen(cur);
    }
    if (num1 > num2) {
        out.data = lst2;
        out.size = lst2_size;
        return out;
    }
    out.data = lst1;
    out.size = lst1_size;
    return out;
}
