#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import Coq.Sorting.Permutation */
/*@ Import Coq Require Import p145_order_by_points */
/*@ Extern Coq
      (Permutation : list Z -> list Z -> Prop)
      (he_abs_spec : Z -> Z -> Prop)
      (p145_signed_digit_score : Z -> Z)
      (p145_order_by_points_output_spec : list Z -> list Z -> Prop)
*/

typedef struct {
    int *data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return->data)) *
           undef_data_at(&(__return->size))
*/;

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

void free_int_array(int *array, int size)
/*@ With l
    Require 0 <= size && Zlength(l) == size &&
            IntArray::full(array, size, l)
    Ensure emp
*/;

int abs(int x)
/*@ Require INT_MIN < x && x <= INT_MAX
    Ensure he_abs_spec(x, __return)
*/;

int signed_digit_score(int x)
/*@ Require INT_MIN < x && x <= INT_MAX
    Ensure __return == p145_signed_digit_score(x)
*/;

int abs(int x)
{
    if (x < 0) {
        return -x;
    }
    return x;
}

int signed_digit_score(int x)
{
    int t = abs(x);
    int msd = 0;
    int sum = 0;

    while (t >= 10) {
        t /= 10;
    }
    msd = t;
    sum += (x >= 0) ? msd : -msd;

    t = abs(x);
    if (t >= 10) {
        int p = 1;

        while (p <= t / 10) {
            p *= 10;
        }
        t %= p;
    } else {
        t = 0;
    }

    while (t > 0) {
        sum += t % 10;
        t /= 10;
    }
    return sum;
}

IntArray *p145_order_by_points(int *nums, int nums_size)
/*@ With lv
    Require 0 <= nums_size && nums_size < INT_MAX &&
            Zlength(lv) == nums_size &&
            (forall (k: Z),
                (0 <= k && k < nums_size) =>
                INT_MIN < Znth(k, lv, 0) && Znth(k, lv, 0) <= INT_MAX) &&
            IntArray::full(nums, nums_size, lv)
    Ensure (__return != 0 &&
            __return->data == 0 &&
            __return->size == 0 &&
            data_at(&(__return->data), int *, 0) *
            data_at(&(__return->size), int, 0) *
            IntArray::full(nums, nums_size, lv))
        ||
           (exists out_data out_lv,
             __return != 0 &&
             out_data != 0 &&
             __return->data == out_data &&
             __return->size == nums_size &&
             Zlength(out_lv) == nums_size &&
             p145_order_by_points_output_spec(lv, out_lv) &&
             data_at(&(__return->data), int *, out_data) *
             data_at(&(__return->size), int, nums_size) *
             IntArray::full(out_data, nums_size, out_lv) *
             IntArray::full(nums, nums_size, lv))
*/
{
    IntArray *out = malloc_int_array_struct();
    int *data;
    int *score;
    int i;

    out->data = 0;
    out->size = 0;

    data = malloc_int_array(nums_size);
    if (data == 0) {
        return out;
    }

    for (i = 0; i < nums_size; ++i) {
        data[i] = nums[i];
    }

    score = malloc_int_array(nums_size);
    if (score == 0) {
        free_int_array(data, nums_size);
        return out;
    }

    for (i = 0; i < nums_size; ++i) {
        score[i] = signed_digit_score(nums[i]);
    }

    for (i = 0; i < nums_size; ++i) {
        int j;

        for (j = 1; j < nums_size; ++j) {
            if (score[j - 1] > score[j]) {
                int m = score[j];
                score[j] = score[j - 1];
                score[j - 1] = m;
                m = data[j];
                data[j] = data[j - 1];
                data[j - 1] = m;
            }
        }
    }

    free_int_array(score, nums_size);
    out->data = data;
    out->size = nums_size;
    return out;
}
