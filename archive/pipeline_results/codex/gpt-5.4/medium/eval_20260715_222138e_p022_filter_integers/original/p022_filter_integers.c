#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef enum {
    PY_INT,
    PY_DOUBLE,
    PY_STRING
} PyType;

typedef struct {
    PyType type;
    int i;
    double d;
    const char *s;
} PyValue;

typedef struct {
    int *data;
    int size;
} IntArray;

extern void *malloc(unsigned long size);

IntArray p022_filter_integers(const PyValue *values, int values_size)
/*@ Require
      0 <= values_size &&
      values_size <= 536870911 &&
      (values_size == 0 || values != 0)
    Ensure
      emp
*/
{
    IntArray out;
    out.size = 0;
    out.data = (int *)malloc(values_size * sizeof(int));
    if (out.data == 0) {
        return out;
    }
    for (int i = 0; i < values_size; i++) {
        if (values[i].type == PY_INT) {
            out.data[out.size++] = values[i].i;
        }
    }
    return out;
}
