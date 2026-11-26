#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
      (p021_rescale_to_unit_input_model : Z -> Z -> Prop)
      (p021_rescale_to_unit_result_model : Z -> Z -> Z -> Prop)
      (p021_rescale_to_unit_result_exists : Z -> Z -> Prop)
*/

typedef struct {
    float *data;
    int size;
} FloatArray;

void *malloc(unsigned long size);

float *p021_rescale_to_unit_data(const float *numbers, int numbers_size)
/*@ Require numbers != 0 &&
            2 <= numbers_size && numbers_size < INT_MAX &&
            p021_rescale_to_unit_input_model(numbers, numbers_size) &&
            emp
    Ensure (__return == 0 &&
            p021_rescale_to_unit_input_model(numbers, numbers_size) &&
            emp)
        ||
           (__return != 0 &&
            p021_rescale_to_unit_result_model(numbers, numbers_size, __return) &&
            emp)
*/
{
    float min = 100000.0f;
    float max = -100000.0f;
    float *out_data = (float *)malloc((unsigned long)numbers_size * sizeof(float));

    if (out_data == 0) {
        return 0;
    }

    for (int i = 0; i < numbers_size; ++i) {
        if (numbers[i] < min) {
            min = numbers[i];
        }
        if (numbers[i] > max) {
            max = numbers[i];
        }
    }

    if (max == min) {
        for (int i = 0; i < numbers_size; ++i) {
            out_data[i] = 0.0f;
        }
        return out_data;
    }

    for (int i = 0; i < numbers_size; ++i) {
        out_data[i] = (numbers[i] - min) / (max - min);
    }
    return out_data;
}

FloatArray p021_rescale_to_unit(const float *numbers, int numbers_size)
/*@ Require numbers != 0 &&
            2 <= numbers_size && numbers_size < INT_MAX &&
            p021_rescale_to_unit_input_model(numbers, numbers_size) &&
            emp
    Ensure p021_rescale_to_unit_input_model(numbers, numbers_size) &&
           p021_rescale_to_unit_result_exists(numbers, numbers_size) &&
           emp
*/
{
    FloatArray out;
    out.data = p021_rescale_to_unit_data(numbers, numbers_size);
    if (out.data == 0) {
        out.size = 0;
        return out;
    }
    out.size = numbers_size;
    return out;
}
