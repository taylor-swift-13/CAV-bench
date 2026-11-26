#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (prime_Z : Z -> Prop)
               (list_product : list Z -> Z)
               (nondecreasing : list Z -> Prop)
               (PrimeFactorization : Z -> list Z -> Prop)
*/

/*@ Import Coq Require Import SimpleC.EE.mid.humaneval.p025_factorize */

typedef struct {
    int *data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return -> data)) *
           undef_data_at(&(__return -> size))
*/;

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

IntArray *p025_factorize(int n)
/*@ With factors out_data out_size
    Require 2 <= n && n < INT_MAX
    Ensure __return != 0 &&
           PrimeFactorization(n, factors) &&
           out_size == Zlength(factors) &&
           1 <= out_size && out_size <= n &&
           store(&(__return -> data), out_data) *
           store(&(__return -> size), out_size) *
           IntArray::seg(out_data, 0, out_size, factors) *
           IntArray::undef_seg(out_data, out_size, n)
*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = 0;
    out->data = malloc_int_array(n);
    int *data = out->data;

    for (int i = 2; i <= n / i; i++) {
        if (n % i == 0) {
            n = n / i;
            data[out->size] = i;
            out->size = out->size + 1;
            i -= 1;
        }
    }
    data[out->size] = n;
    out->size = out->size + 1;
    return out;
}
