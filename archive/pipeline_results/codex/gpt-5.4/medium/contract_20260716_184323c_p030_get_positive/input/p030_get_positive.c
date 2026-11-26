#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

typedef struct {
    float *data;
    int size;
} FloatArray;

FloatArray p030_get_positive(const float *l, int l_size)
/*@ With l0
    Require
      0 <= l_size && l_size < INT_MAX &&
      Zlength(l0) == l_size &&
      FloatArray::full(l, l_size, l0)
    Ensure
      FloatArray::full(l, l_size, l0)
*/
{
    FloatArray out;
    out.size = 0;
    out.data = (float *)malloc((size_t)l_size * sizeof(float));
    if (out.data == NULL) {
        return out;
    }
    for (int i = 0; i < l_size; i++) {
        if (l[i] > 0) {
            out.data[out.size++] = l[i];
        }
    }
    return out;
}
