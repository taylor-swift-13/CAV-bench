#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq (valid_paren_group : list Z -> Prop) */
/*@ Extern Coq (valid_paren_string : list Z -> Prop) */
/*@ Extern Coq (parse_nested_parens_result : list Z -> list Z) */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p006_parse_nested_parens */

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
/*@ With l len
    Require 0 <= len && len < INT_MAX &&
            Zlength(l) == len &&
            (forall (k: Z), (0 <= k && k < len) => Znth(k, l, 0) != 0) &&
            valid_paren_string(l) &&
            CharArray::full(paren_string, len + 1, app(l, cons(0, nil)))
    Ensure exists out_data out_vals,
           out_vals == parse_nested_parens_result(l) &&
           Zlength(out_vals) <= len &&
           __return != 0 &&
           __return->data == out_data &&
           __return->size == Zlength(out_vals) &&
           IntArray::full(out_data, Zlength(out_vals), out_vals) *
           IntArray::undef_seg(out_data, Zlength(out_vals), len) *
           CharArray::full(paren_string, len + 1, app(l, cons(0, nil)))
*/
{
    IntArray *out = malloc_int_array_struct();
    int n = strlen(paren_string) /*@ where l = l, n = len */;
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
