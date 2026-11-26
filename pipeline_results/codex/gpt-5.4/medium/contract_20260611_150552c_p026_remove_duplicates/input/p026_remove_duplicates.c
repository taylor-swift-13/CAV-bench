/*
From a vector of integers, remove all elements that occur more than once.
Keep order of elements left the same as in the input.
>>> p026_remove_duplicates({1, 2, 3, 2, 4})
{1, 3, 4}
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq (contains_spec : Z -> list Z -> Z -> Prop) */
/*@ Extern Coq (problem_26_spec : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import p026_remove_duplicates */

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

void free_int_array(int *array, int size)
/*@ With l
    Require size >= 0 && size == Zlength(l) &&
            IntArray::full(array, size, l)
    Ensure emp
*/;

int contains(int *a, int n, int x)
/*@ With l
    Require 0 <= n && n < INT_MAX &&
            n == Zlength(l) &&
            IntArray::full(a, n, l)
    Ensure contains_spec(x, l, __return) &&
           IntArray::full(a, n, l)
*/
{
    int i;

    for (i = 0; i < n; i++) {
        if (a[i] == x) {
            return 1;
        }
    }
    return 0;
}

IntArray *p026_remove_duplicates(int *numbers, int numbers_size)
/*@ With input
    Require 0 <= numbers_size && numbers_size < INT_MAX &&
            numbers_size == Zlength(input) &&
            IntArray::full(numbers, numbers_size, input)
    Ensure exists output_data, exists output,
             __return != 0 &&
             0 <= Zlength(output) && Zlength(output) <= numbers_size &&
             problem_26_spec(input, output) &&
             store(&(__return -> data), output_data) *
             store(&(__return -> size), Zlength(output)) *
             IntArray::full(output_data, Zlength(output), output) *
             IntArray::full(numbers, numbers_size, input)
*/
{
    IntArray *out = malloc_int_array_struct();
    int *has1 = malloc_int_array(numbers_size);
    int *has2 = malloc_int_array(numbers_size);
    int has1_size = 0;
    int has2_size = 0;
    int output_size = 0;
    int i;

    out->size = 0;
    out->data = 0;

    for (i = 0; i < numbers_size; i++) {
        has1[i] = 0;
        has2[i] = 0;
    }

    for (i = 0; i < numbers_size; i++) {
        int current = numbers[i];
        int in_has2 = contains(has2, has2_size, current);
        if (in_has2) {
            continue;
        }
        if (contains(has1, has1_size, current)) {
            has2[has2_size] = current;
            has2_size = has2_size + 1;
        } else {
            has1[has1_size] = current;
            has1_size = has1_size + 1;
        }
    }

    for (i = 0; i < numbers_size; i++) {
        int current = numbers[i];
        if (!contains(has2, has2_size, current)) {
            output_size = output_size + 1;
        }
    }

    out->size = output_size;
    out->data = malloc_int_array(output_size);

    output_size = 0;
    for (i = 0; i < numbers_size; i++) {
        int current = numbers[i];
        if (!contains(has2, has2_size, current)) {
            out->data[output_size] = current;
            output_size = output_size + 1;
        }
    }

    free_int_array(has1, numbers_size);
    free_int_array(has2, numbers_size);

    return out;
}
