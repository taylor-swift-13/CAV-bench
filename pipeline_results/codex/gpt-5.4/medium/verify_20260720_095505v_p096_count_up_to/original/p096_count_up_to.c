#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.humaneval.p096_count_up_to */

/*@ Extern Coq
      (p096_strictly_increasing : list Z -> Prop)
      (p096_prime_list_below : Z -> list Z -> Prop)
 */

typedef struct {
    int* data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return -> data)) *
           undef_data_at(&(__return -> size))
*/;

int *malloc_int_array(int size)
/*@ Require size >= 0 && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

IntArray *p096_count_up_to(int n)
/*@ With out_data out_size primes
    Require 0 <= n && n < INT_MAX
    Ensure __return != 0 &&
           out_data != 0 &&
           0 <= out_size && out_size <= n &&
           Zlength(primes) == out_size &&
           p096_prime_list_below(n, primes) &&
           store(&(__return -> data), out_data) *
           store(&(__return -> size), out_size) *
           IntArray::full(out_data, out_size, primes) *
           IntArray::undef_seg(out_data, out_size, n)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->data = malloc_int_array(n);
    int *data = out->data;
    int output_size = 0;
    out->size = 0;
    int i;
    int d;

    if (n > 2) {
        for (i = 2; i < n; i++) {
            if (output_size == 0) {
                data[output_size] = i;
                output_size = output_size + 1;
            } else {
                int j;
                int isp = 1;

                j = 0;
                while (j < output_size) {
                    d = data[j];
                    if (d <= 0) break;
                    if (d > i / d) break;
                    if (i % d == 0) isp = 0;
                    j = j + 1;
                }
                if (isp) {
                    data[output_size] = i;
                    output_size = output_size + 1;
                }
            }
        }
    }
    out->size = output_size;
    return out;
}
