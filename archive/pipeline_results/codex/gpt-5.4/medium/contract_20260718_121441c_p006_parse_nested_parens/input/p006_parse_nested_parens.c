#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq
      (ValidNestedParensInput : list Z -> Prop)
      (ParseNestedParensSpec : list Z -> list Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p006_parse_nested_parens */

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return->data)) *
           undef_data_at(&(__return->size))
*/;

int *malloc_int_array(int size)
/*@ Require size >= 0 && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/;

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

IntArray *p006_parse_nested_parens(char *paren_string)
/*@ With s n
    Require 0 <= n && n < INT_MAX &&
            Zlength(s) == n &&
            (forall (k: Z),
              (0 <= k && k < n) =>
              (Znth(k, s, 0) == 32 ||
               Znth(k, s, 0) == 40 ||
               Znth(k, s, 0) == 41)) &&
            ValidNestedParensInput(s) &&
            CharArray::full(paren_string, n + 1, app(s, cons(0, nil)))
    Ensure exists out data suffix,
             ParseNestedParensSpec(s, out) &&
             0 <= Zlength(out) &&
             Zlength(out) <= n &&
             Zlength(suffix) == n - Zlength(out) &&
             __return != 0 &&
             store(&(__return->size), int, Zlength(out)) *
             store(&(__return->data), int *, data) *
             IntArray::full(data, n, app(out, suffix)) *
             CharArray::full(paren_string, n + 1, app(s, cons(0, nil)))
*/
{
    IntArray *out = malloc_int_array_struct();
    int n = strlen(paren_string);
    out->size = 0;
    out->data = malloc_int_array(n);
    int *data = out->data;
    int level = 0;
    int max_level = 0;
    int in_group = 0;
    int i;

    for (i = 0; i < n; i++) {
        if (paren_string[i] == 32) {
            if (in_group) {
                data[out->size] = max_level;
                out->size = out->size + 1;
                level = 0;
                max_level = 0;
                in_group = 0;
            }
        } else {
            in_group = 1;
            if (paren_string[i] == 40) {
                level = level + 1;
                if (level > max_level) {
                    max_level = level;
                }
            } else {
                if (level > 0) {
                    level = level - 1;
                }
            }
        }
    }

    if (in_group) {
        data[out->size] = max_level;
        out->size = out->size + 1;
    }

    return out;
}
