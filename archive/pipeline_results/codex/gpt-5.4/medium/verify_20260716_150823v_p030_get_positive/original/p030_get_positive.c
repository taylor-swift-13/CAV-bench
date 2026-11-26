#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

extern void* malloc(unsigned long size);

/*@ Extern Coq (get_positive_result : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import humaneval.p030_get_positive */

int p030_get_positive(const int* l, int l_size, int** out_data)
/*@ With (src : list Z)
    Require
      0 <= l_size &&
      Zlength(src) == l_size &&
      l_size <= INT_MAX / 4 &&
      IntArray::full(l, l_size, src) *
      has_ptr_permission(out_data)
    Ensure
      IntArray::full(l, l_size, src) *
      has_ptr_permission(out_data) &&
      ((__return == 0 && *out_data == 0) ||
       (exists out,
          get_positive_result(src, out) &&
          0 <= __return &&
          __return <= l_size &&
          __return == Zlength(out) &&
          IntArray::full(*out_data, __return, out)))
*/
{
    int out_size = 0;
    int* data = (int*)malloc(l_size * sizeof(int));

    *out_data = 0;
    if (data == 0) {
        return 0;
    }

    for (int i = 0; i < l_size; ++i) {
        if (l[i] > 0) {
            data[out_size++] = l[i];
        }
    }
    *out_data = data;
    return out_size;
}
