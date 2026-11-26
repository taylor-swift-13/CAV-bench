#include "string.h"

#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"

void *malloc(unsigned long size);
void free(void *ptr);
void *realloc(void *ptr, unsigned long size);

/*@ Extern Coq (SeparatedParenGroups : list Z -> list (list Z) -> Prop) */
/*@ Extern Coq (RowsPrefix : list (list Z) -> list (list Z) -> Prop) */
/*@ Import Coq Require Import p001_separate_paren_groups. */

char **p001_separate_paren_groups(const char *paren_string, int *returnSize)
/*@ With (str : list Z)
    Require
      0 <= Zlength(str) &&
      Zlength(str) <= 1073741822 &&
      (forall (k : Z), (0 <= k && k < Zlength(str)) => Znth(k, str, 0) != 0) &&
      has_int_permission(returnSize) &&
      CharArray::full(paren_string, Zlength(str) + 1, app(str, cons(0, nil))) &&
      (exists full_rows,
        SeparatedParenGroups(str, full_rows))
    Ensure
      exists (rows : list (list Z)) (full_rows : list (list Z)),
        SeparatedParenGroups(str, full_rows) &&
        RowsPrefix(rows, full_rows) &&
        *returnSize == Zlength(rows) &&
        CharPtrArray2::full(__return, Zlength(rows), rows) *
        CharArray::full(paren_string, Zlength(str) + 1, app(str, cons(0, nil)))
*/
{
    char **out;
    char *current;
    int level;
    int cur_len;
    int cur_cap;
    int out_len;
    int out_cap;
    int i;

    out = NULL;
    current = NULL;
    level = 0;
    cur_len = 0;
    cur_cap = 0;
    out_len = 0;
    out_cap = 0;
    *returnSize = 0;

    for (i = 0; paren_string[i] != '\0'; i++) {
        char chr = paren_string[i];
        if (chr != '(' && chr != ')') {
            continue;
        }

        if (cur_len + 2 > cur_cap) {
            int new_cap = cur_cap == 0 ? 16 : cur_cap * 2;
            char *tmp = (char *)realloc(current, new_cap);
            if (tmp == NULL) {
                free(current);
                *returnSize = out_len;
                return out;
            }
            current = tmp;
            cur_cap = new_cap;
        }

        current[cur_len++] = chr;
        current[cur_len] = '\0';

        if (chr == '(') {
            level += 1;
        } else {
            level -= 1;
            if (level == 0) {
                if (out_len == out_cap) {
                    int new_cap = out_cap == 0 ? 4 : out_cap * 2;
                    char **tmp = (char **)realloc(out, new_cap * sizeof(char *));
                    if (tmp == NULL) {
                        free(current);
                        *returnSize = out_len;
                        return out;
                    }
                    out = tmp;
                    out_cap = new_cap;
                }
                out[out_len] = (char *)malloc(cur_len + 1);
                if (out[out_len] == NULL) {
                    free(current);
                    *returnSize = out_len;
                    return out;
                }
                memcpy(out[out_len], current, cur_len + 1);
                out_len += 1;
                cur_len = 0;
                if (current != NULL) {
                    current[0] = '\0';
                }
            }
        }
    }

    free(current);
    *returnSize = out_len;
    return out;
}
