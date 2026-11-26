#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p000_has_close_elements(float* numbers, int numbers_size, float threshold)
/*@ Require numbers_size == 0
    Ensure __return == 0
*/
{
    int i, j;
    float diff;

    for (i = 0; i < numbers_size; i++)
        for (j = i + 1; j < numbers_size; j++)
        {
            diff = numbers[i] - numbers[j];
            if (diff < 0.0f) {
                diff = -diff;
            }
            if (diff < threshold)
                return 1;
        }

    return 0;
}
