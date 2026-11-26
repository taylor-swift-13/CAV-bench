#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"
#include "float_array_def.h"

typedef struct {
    float* data;
    int size;
} FloatArray;

void *malloc(unsigned long size);

FloatArray p030_get_positive(const float* l, int l_size)
/*@ With xs
    Require
      0 <= l_size && l_size < INT_MAX &&
      Zlength(xs) == l_size &&
      (forall (i: Z), (0 <= i && i < l_size) => fp32_isFinite(Znth(i, xs, fp32(0.0)))) &&
      FloatArray::full(l, l_size, xs)
    Ensure
      FloatArray::full(l, l_size, xs)
*/
{
    FloatArray out;
    out.size = 0;
    out.data = (float*)malloc(l_size * sizeof(float));
    if (out.data == 0) {
        return out;
    }
    for (int i = 0; i < l_size; i++) {
        if (l[i] > 0) {
            out.data[out.size++] = l[i];
        }
    }
    return out;
}
