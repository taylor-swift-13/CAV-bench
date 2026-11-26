#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    float *data;
    int size;
} FloatArray;

float *malloc_float_array(int n)
/*@ Require 0 < n && n < INT_MAX && emp
    Ensure (__return == 0 && emp)
        || (__return != 0 &&
            UIntArray::undef_full((unsigned int *)__return, n))
*/
;

unsigned int read_float_bits(const float *numbers, int n, int i)
/*@ With nums
    Require 0 <= i && i < n &&
            UIntArray::full((unsigned int *)numbers, n, nums)
    Ensure __return == Znth(i, nums, 0) &&
           UIntArray::full((unsigned int *)numbers, n, nums)
*/
;

void init_pair_slots(float *out, unsigned int x, unsigned int y)
/*@ Require UIntArray::undef_full((unsigned int *)out, 2)
    Ensure UIntArray::full((unsigned int *)out, 2, cons(x, cons(y, nil)))
*/
;

unsigned int read_pair_slot(const float *out, int i)
/*@ With pair
    Require 0 <= i && i < 2 &&
            UIntArray::full((unsigned int *)out, 2, pair)
    Ensure __return == Znth(i, pair, 0) &&
           UIntArray::full((unsigned int *)out, 2, pair)
*/
;

void write_pair_slots(float *out, unsigned int x, unsigned int y)
/*@ With pair
    Require UIntArray::full((unsigned int *)out, 2, pair)
    Ensure UIntArray::full((unsigned int *)out, 2, cons(x, cons(y, nil)))
*/
;

int pair_is_closer(unsigned int a, unsigned int b, unsigned int x, unsigned int y)
/*@ Require emp
    Ensure 0 <= __return && __return <= 1 && emp
*/
;

int pair_needs_swap(unsigned int x, unsigned int y)
/*@ Require emp
    Ensure 0 <= __return && __return <= 1 && emp
*/
;

FloatArray p020_find_closest_elements(const float *numbers, int numbers_size)
/*@ With nums
    Require numbers != 0 &&
            2 <= numbers_size && numbers_size < INT_MAX &&
            UIntArray::full((unsigned int *)numbers, numbers_size, nums)
    Ensure (__return.size == 0 &&
            __return.data == 0 &&
            UIntArray::full((unsigned int *)numbers, numbers_size, nums))
        ||
           (__return.size == 2 &&
            __return.data != 0 &&
            (exists i j,
              0 <= i && i < numbers_size &&
              0 <= j && j < numbers_size &&
              i != j &&
              UIntArray::full((unsigned int *)numbers, numbers_size, nums) *
              UIntArray::full(
                (unsigned int *)__return.data,
                2,
                cons(Znth(i, nums, 0), cons(Znth(j, nums, 0), nil)))))
*/
{
    FloatArray out;
    out.data = malloc_float_array(2);
    out.size = 2;

    if (out.data == 0) {
        out.size = 0;
        return out;
    }

    {
        unsigned int first = read_float_bits(numbers, numbers_size, 0);
        unsigned int second = read_float_bits(numbers, numbers_size, 1);
        init_pair_slots(out.data, first, second);
    }

    for (int i = 0; i < numbers_size; ++i) {
        for (int j = i + 1; j < numbers_size; ++j) {
            unsigned int left = read_float_bits(numbers, numbers_size, i);
            unsigned int right = read_float_bits(numbers, numbers_size, j);
            unsigned int cur0 = read_pair_slot(out.data, 0);
            unsigned int cur1 = read_pair_slot(out.data, 1);

            if (pair_is_closer(left, right, cur0, cur1)) {
                write_pair_slots(out.data, left, right);
            }
        }
    }

    {
        unsigned int left = read_pair_slot(out.data, 0);
        unsigned int right = read_pair_slot(out.data, 1);

        if (pair_needs_swap(left, right)) {
            write_pair_slots(out.data, right, left);
        }
    }

    return out;
}
