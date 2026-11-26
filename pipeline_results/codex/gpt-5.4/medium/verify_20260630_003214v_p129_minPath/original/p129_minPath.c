#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "int_ptr_array2_def.h"

/*@ Extern Coq (PermutationGrid129 : Z -> list (list Z) -> Prop)
               (MinPathValues129 : Z -> list (list Z) -> Z -> list Z -> Prop) */
/*@ Import Coq Require Import p129_minPath */

typedef struct {
    int *data;
    int size;
} IntArray;

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

IntArray p129_minPath(int** grid, int n, int k)
/*@ With rows
    Require
      2 <= n && n * n <= INT_MAX &&
      1 <= k && k < INT_MAX &&
      PermutationGrid129(n, rows) &&
      IntPtrArray2::full(grid, n, rows)
    Ensure
      exists out_data values,
        MinPathValues129(n, rows, k, values) &&
        store(&(__return->data), int *, out_data) *
        store(&(__return->size), int, k) *
        IntArray::full(out_data, k, values) *
        IntPtrArray2::full(grid, n, rows)
*/
{
    int i, j, x, y, min;
    IntArray out;
    out.size = k;
    out.data = malloc_int_array(k);

    for (i = 0; i < n; i++) {
        for (j = 0; j < n; j++) {
            if (grid[i][j] == 1) {
                x = i;
                y = j;
            }
        }
    }

    min = n * n;
    if (x > 0 && grid[x - 1][y] < min) min = grid[x - 1][y];
    if (x < n - 1 && grid[x + 1][y] < min) min = grid[x + 1][y];
    if (y > 0 && grid[x][y - 1] < min) min = grid[x][y - 1];
    if (y < n - 1 && grid[x][y + 1] < min) min = grid[x][y + 1];

    for (i = 0; i < k; i++) {
        if (i % 2 == 0) out.data[i] = 1;
        else out.data[i] = min;
    }

    return out;
}
