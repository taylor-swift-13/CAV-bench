#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"
#include <limits.h>
#include <stddef.h>
#include <stdlib.h>

typedef struct {
    char **data;
    int size;
} StrArray;

char *strstr(const char *s1, const char *s2);

StrArray p007_filter_by_substring(char **strings, int strings_size, const char *substring)
/*@ With rows sub
    Require 0 <= strings_size && strings_size < INT_MAX &&
            Zlength(rows) == strings_size &&
            (forall (r: Z),
              (0 <= r && r < strings_size) =>
              0 < Zlength(Znth(r, rows, nil)) &&
              Znth(Zlength(Znth(r, rows, nil)) - 1, Znth(r, rows, nil), 0) == 0 &&
              (forall (k: Z),
                (0 <= k && k < Zlength(Znth(r, rows, nil)) - 1) =>
                Znth(k, Znth(r, rows, nil), 0) != 0)) &&
            Znth(Zlength(sub), app(sub, cons(0, nil)), 0) == 0 &&
            (forall (k: Z), (0 <= k && k < Zlength(sub)) => Znth(k, sub, 0) != 0) &&
            CharPtrArray2::full(strings, strings_size, rows) *
            CharArray::full(substring, Zlength(sub) + 1, app(sub, cons(0, nil)))
    Ensure CharPtrArray2::full(strings, strings_size, rows) *
           CharArray::full(substring, Zlength(sub) + 1, app(sub, cons(0, nil)))
*/
{
    StrArray out;
    out.size = 0;
    out.data = (char **)malloc((size_t)strings_size * sizeof(char *));
    if (out.data == NULL) {
        return out;
    }
    for (int i = 0; i < strings_size; i++) {
        if (strstr(strings[i], substring) != NULL) {
            out.data[out.size++] = strings[i];
        }
    }
    return out;
}
