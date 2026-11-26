#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

typedef unsigned long size_t;

typedef struct FloatArray {
    float *data;
    int size;
} FloatArray;

float *malloc_float_array(size_t n)
/*@ Require
      0 <= n && n <= INT_MAX && emp
    Ensure
      (__return == 0 && emp) ||
      FloatArray::undef_full(__return, n)
 */
;

FloatArray p030_get_positive(const float *l, int l_size)
/*@ With (src : list fp32)
    Require
      0 <= l_size && l_size <= INT_MAX &&
      Zlength(src) == l_size &&
      FloatArray::full(l, l_size, src)
    Ensure
      FloatArray::full(l, l_size, src) &&
      ((__return->data == 0 && __return->size == 0) ||
       (0 <= __return->size && __return->size <= l_size &&
        exists outl idxs,
          Zlength(outl) == __return->size &&
          Zlength(idxs) == __return->size &&
          FloatArray::full(__return->data, __return->size, outl) &&
          (forall (k : Z),
             (0 <= k && k < __return->size) =>
             0 <= idxs[k] && idxs[k] < l_size &&
             outl[k] == src[idxs[k]] &&
             src[idxs[k]] > 0.0f) &&
          (forall (k1 : Z) (k2 : Z),
             (0 <= k1 && k1 < k2 && k2 < __return->size) =>
             idxs[k1] < idxs[k2]) &&
          (forall (i : Z),
             (0 <= i && i < l_size && src[i] > 0.0f) =>
             (exists k, 0 <= k && k < __return->size && idxs[k] == i))))
 */
{
    FloatArray out;
    out.size = 0;
    out.data = malloc_float_array(l_size);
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
