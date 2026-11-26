#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "int_ptr_array2_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

IntArray *malloc_int_array_box(void)
/*@ Require emp
    Ensure __return != 0 &&
           __return->data == 0 &&
           __return->size == 0
*/;

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

IntArray *p087_get_row(int **lst, const int *row_sizes, int rows, int x)
/*@ With rows_l size_l
    Require 0 <= rows && rows < INT_MAX &&
            Zlength(rows_l) == rows &&
            Zlength(size_l) == rows &&
            (forall (i: Z), (0 <= i && i < rows) =>
                0 <= size_l[i] &&
                size_l[i] == Zlength(rows_l[i])) &&
            0 <= sum(size_l) &&
            2 * sum(size_l) < INT_MAX &&
            IntPtrArray2::full(lst, rows, rows_l) *
            IntArray::full(row_sizes, rows, size_l)
    Ensure exists out_data out_size out_l,
             __return != 0 &&
             __return->data == out_data &&
             __return->size == out_size &&
             out_data != 0 &&
             0 <= out_size &&
             out_size <= sum(size_l) &&
             Zlength(out_l) == 2 * out_size &&
             (forall (k: Z), (0 <= k && k < out_size) =>
                 0 <= out_l[2 * k] &&
                 out_l[2 * k] < rows &&
                 0 <= out_l[2 * k + 1] &&
                 out_l[2 * k + 1] < size_l[out_l[2 * k]] &&
                 rows_l[out_l[2 * k]][out_l[2 * k + 1]] == x) &&
             (forall (k1: Z) (k2: Z), (0 <= k1 && k1 < k2 && k2 < out_size) =>
                 out_l[2 * k1] < out_l[2 * k2] ||
                 (out_l[2 * k1] == out_l[2 * k2] &&
                  out_l[2 * k1 + 1] > out_l[2 * k2 + 1])) &&
             (forall (i: Z) (j: Z),
                 (0 <= i && i < rows &&
                  0 <= j && j < size_l[i] &&
                  rows_l[i][j] == x) =>
                 (exists k, 0 <= k && k < out_size &&
                            out_l[2 * k] == i &&
                            out_l[2 * k + 1] == j)) &&
             IntPtrArray2::full(lst, rows, rows_l) *
             IntArray::full(row_sizes, rows, size_l) *
             IntArray::full(out_data, 2 * out_size, out_l)
*/
{
    IntArray *out = malloc_int_array_box();
    int total_cells = 0;

    for (int i = 0; i < rows; ++i) {
        total_cells += row_sizes[i];
    }

    out->size = 0;
    out->data = malloc_int_array(total_cells * 2);

    for (int i = 0; i < rows; ++i) {
        for (int j = row_sizes[i] - 1; j >= 0; --j) {
            if (lst[i][j] == x) {
                out->data[out->size * 2] = i;
                out->data[out->size * 2 + 1] = j;
                out->size += 1;
            }
        }
    }

    return out;
}
