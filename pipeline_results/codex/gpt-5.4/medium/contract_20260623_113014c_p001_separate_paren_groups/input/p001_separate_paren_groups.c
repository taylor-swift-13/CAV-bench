#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct StringArray {
    char **data;
    int size;
} StringArray;

/*@ Extern Coq (SeparateParenInput : list Z -> Prop)
               (SeparateParenGroupsSpec : list Z -> list (list Z) -> Prop)
               (CStringArraySlots : Z -> Z -> Assertion)
               (StringArrayResult : Z -> list (list Z) -> Assertion)
 */

/*@ Import Coq Require Import SimpleC.EE.humaneval.p001_separate_paren_groups */

char *malloc_char_buffer(int n)
/*@ Require 0 < n && n < INT_MAX && emp
    Ensure CharArray::undef_full(__return, n)
 */
;

char **malloc_cstring_array_slots(int n)
/*@ Require 0 < n && n < INT_MAX && emp
    Ensure CStringArraySlots(__return, n)
 */
;

void p001_separate_paren_groups(char *paren_string, StringArray *out)
/*@ With chars n out_data0 out_size0
    Require SeparateParenInput(chars) &&
            0 <= n && n < INT_MAX &&
            Zlength(chars) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, chars, 0) != 0) &&
            out != 0 &&
            CharArray::full(paren_string, n + 1, app(chars, cons(0, nil))) *
            store(&(out->data), out_data0) *
            store(&(out->size), out_size0)
    Ensure exists groups data,
            SeparateParenGroupsSpec(chars, groups) &&
            store(&(out->data), data) *
            store(&(out->size), Zlength(groups)) *
            StringArrayResult(data, groups) *
            CharArray::full(paren_string, n + 1, app(chars, cons(0, nil)))
*/
{
    char **result_data;
    char *group;
    int i;
    int j;
    int k;
    int ch;
    int level;
    int group_count;
    int group_start;
    int group_len;

    group_count = 0;
    level = 0;
    i = 0;
    while (paren_string[i] != '\0') {
        ch = paren_string[i];
        if (ch == '(') {
            level = level + 1;
        } else if (ch == ')') {
            level = level - 1;
            if (level == 0) {
                group_count = group_count + 1;
            }
        }
        i = i + 1;
    }

    result_data = malloc_cstring_array_slots(group_count);
    out->data = result_data;
    out->size = 0;

    i = 0;
    while (paren_string[i] != '\0') {
        while (paren_string[i] == ' ') {
            i = i + 1;
        }
        if (paren_string[i] == '\0') {
            break;
        }

        group_start = i;
        group_len = 0;
        level = 0;
        while (1) {
            ch = paren_string[i];
            if (ch == '(') {
                level = level + 1;
                group_len = group_len + 1;
            } else if (ch == ')') {
                level = level - 1;
                group_len = group_len + 1;
                if (level == 0) {
                    break;
                }
            }
            i = i + 1;
        }

        group = malloc_char_buffer(group_len + 1);
        j = group_start;
        k = 0;
        while (j <= i) {
            ch = paren_string[j];
            if (ch == '(' || ch == ')') {
                group[k] = ch;
                k = k + 1;
            }
            j = j + 1;
        }
        group[group_len] = '\0';

        out->data[out->size] = group;
        out->size = out->size + 1;
        i = i + 1;
    }
}
