#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (count_occ_z : list Z -> Z -> Z) */

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/
;

void free_int_array(int *array, int init_size, int size)
/*@ With l
    Require 0 <= init_size && init_size <= size && size < INT_MAX &&
            Zlength(l) == init_size &&
            IntArray::seg(array, 0, init_size, l) *
            IntArray::undef_seg(array, init_size, size)
    Ensure emp
*/
;

int p069_search(int *lst, int lst_size)
/*@ With l
    Require 1 <= lst_size && lst_size < INT_MAX &&
            Zlength(l) == lst_size &&
            (forall (i: Z), (0 <= i && i < lst_size) => 0 < l[i]) &&
            IntArray::full(lst, lst_size, l)
    Ensure ((__return == -1 &&
              (forall (x: Z), 0 < x => count_occ_z(l, x) < x)) ||
             (0 < __return &&
              __return <= count_occ_z(l, __return) &&
              (forall (x: Z), (0 < x && x <= count_occ_z(l, x)) => x <= __return))) &&
            IntArray::full(lst, lst_size, l)
*/
{
    int* vals;
    int* cnts;
    int freq_size = 0;
    int max = -1;

    vals = malloc_int_array(lst_size);
    cnts = malloc_int_array(lst_size);
    if (vals == 0 || cnts == 0) {
        return -1;
    }

    int i;
    int current = 0;
    int has = 0;
    int j = 0;

    for (i = 0; i < lst_size; i++) {
        current = lst[i];
        has = 0;

        for (j = 0; j < freq_size; j++) {
            if (current == vals[j]) {
                cnts[j] += 1;
                has = 1;
                if (cnts[j] >= vals[j] && vals[j] > max) {
                    max = vals[j];
                }
                break;
            }
        }

        if (has == 0) {
            vals[freq_size] = current;
            cnts[freq_size] = 1;
            freq_size += 1;
            if (max == -1 && current == 1) {
                max = 1;
            }
        }
    }

    free_int_array(vals, freq_size, lst_size);
    free_int_array(cnts, freq_size, lst_size);
    return max;
}
