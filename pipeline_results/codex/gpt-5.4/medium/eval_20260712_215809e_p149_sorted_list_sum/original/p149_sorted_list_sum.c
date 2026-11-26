#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"
#include "string.h"

/*@ Extern Coq (sorted_list_sum_spec_149 : list (list Z) -> list (list Z) -> Prop) */
/*@ Import Coq Require Import p149_sorted_list_sum */

typedef struct {
    char **data;
    int size;
} StrArray;

char **malloc_char_ptr_array(int size)
/*@ Require 0 < size && size < INT_MAX && emp
    Ensure __return != 0 && PtrArray::undef_full(__return, size)
*/;

char *malloc_char_array(int size)
/*@ Require 0 < size && size < INT_MAX && emp
    Ensure __return != 0 && CharArray::undef_full(__return, size)
*/;

StrArray p149_sorted_list_sum(const char **lst, int lst_size)
/*@ With rows strs
    Require
      0 <= lst_size && lst_size < INT_MAX &&
      Zlength(rows) == lst_size &&
      Zlength(strs) == lst_size &&
      (forall (k: Z),
        (0 <= k && k < lst_size) =>
          (valid_string(Znth(k, strs, nil)) &&
           string_length(Znth(k, strs, nil)) + 1 < INT_MAX &&
           Znth(k, rows, nil) == c_string(Znth(k, strs, nil)) &&
           Zlength(Znth(k, rows, nil)) == string_length(Znth(k, strs, nil)) + 1)) &&
      CharPtrArray2::full(lst, lst_size, rows)
    Ensure
      exists out_rows out_strs,
        0 <= __return->size && __return->size <= lst_size &&
        Zlength(out_rows) == __return->size &&
        Zlength(out_strs) == __return->size &&
        (forall (k: Z),
          (0 <= k && k < __return->size) =>
            (valid_string(Znth(k, out_strs, nil)) &&
             string_length(Znth(k, out_strs, nil)) + 1 < INT_MAX &&
             Znth(k, out_rows, nil) == c_string(Znth(k, out_strs, nil)) &&
             Zlength(Znth(k, out_rows, nil)) == string_length(Znth(k, out_strs, nil)) + 1)) &&
        sorted_list_sum_spec_149(strs, out_strs) &&
        ((__return->size == 0 && __return->data == 0) ||
         (__return->size > 0 &&
          CharPtrArray2::full(__return->data, __return->size, out_rows))) &&
        CharPtrArray2::full(lst, lst_size, rows)
*/
{
    StrArray out;
    int even_count = 0;
    int i;

    out.data = (char **)0;
    out.size = 0;

    for (i = 0; i < lst_size; ++i) {
        int len = strlen((char *)lst[i]);
        if (len % 2 == 0) {
            even_count++;
        }
    }

    if (even_count == 0) {
        return out;
    }

    out.data = malloc_char_ptr_array(even_count);

    for (i = 0; i < lst_size; ++i) {
        int len = strlen((char *)lst[i]);
        if (len % 2 == 0) {
            char *copy = malloc_char_array(len + 1);
            int k = 0;
            int pos;

            while (k <= len) {
                copy[k] = lst[i][k];
                ++k;
            }

            pos = out.size;
            while (pos > 0) {
                int prev_len = strlen(out.data[pos - 1]);
                if (prev_len < len) {
                    break;
                }
                if (prev_len == len && strcmp(out.data[pos - 1], copy) <= 0) {
                    break;
                }
                out.data[pos] = out.data[pos - 1];
                --pos;
            }

            out.data[pos] = copy;
            out.size++;
        }
    }

    return out;
}
