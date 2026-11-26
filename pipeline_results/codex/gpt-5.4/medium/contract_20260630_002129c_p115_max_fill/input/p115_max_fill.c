#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (IntPtrArray2::full : Z -> Z -> list (list Z) -> Assertion)
               (IntPtrArray2::missing_i : Z -> Z -> Z -> Z -> list (list Z) -> Assertion)
*/

/*@ include strategies "int_ptr_array2.strategies" */

int p115_max_fill(int** grid, int grid_rows, int grid_cols, int capacity)
/*@ With rows
    Require 1 <= grid_rows && grid_rows <= 100 &&
            1 <= grid_cols && grid_cols <= 100 &&
            1 <= capacity && capacity <= 10 &&
            Zlength(rows) == grid_rows &&
            (forall (i: Z), (0 <= i && i < grid_rows) => (Zlength(rows[i]) == grid_cols)) &&
            (forall (i: Z) (j: Z), (0 <= i && i < grid_rows && 0 <= j && j < grid_cols) => (0 <= rows[i][j] && rows[i][j] <= 1)) &&
            IntPtrArray2::full(grid, grid_rows, rows)
    Ensure exists drops,
           Zlength(drops) == grid_rows &&
           __return == sum(drops) &&
           (forall (i: Z), (0 <= i && i < grid_rows) =>
               (0 <= drops[i] &&
                drops[i] == (sum(rows[i]) + capacity - 1) / capacity)) &&
           IntPtrArray2::full(grid, grid_rows, rows)
*/
{
    int out = 0;
    for (int i = 0; i < grid_rows; i++) {
        int sum = 0;
        for (int j = 0; j < grid_cols; j++) {
            sum += grid[i][j];
        }
        if (sum > 0) {
            out += (sum - 1) / capacity + 1;
        }
    }
    return out;
}
