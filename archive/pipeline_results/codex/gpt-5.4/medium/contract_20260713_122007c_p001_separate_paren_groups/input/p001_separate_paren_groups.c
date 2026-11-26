#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"

void *malloc(int size);
void *realloc(void *ptr, int size);
void free(void *ptr);
void *memcpy(void *dest, void *src, int n);

typedef struct {
    char **data;
    int size;
} StringArray;

/*@ Extern Coq (separate_paren_groups_input : list Z -> Prop)
               (separate_paren_groups_result : list Z -> list (list Z) -> Prop)
*/

/*@ Import Coq Require Import SimpleC.EE.humaneval.p001_separate_paren_groups */

StringArray p001_separate_paren_groups(const char *paren_string)
/*@ With chars n
    Require 0 <= n && n <= 1073741822 &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, chars, 0) != 0) &&
            CharArray::full(paren_string, n + 1, app(chars, cons(0, nil)))
    Ensure exists rows,
            separate_paren_groups_result(chars, rows) &&
            CharArray::full(paren_string, n + 1, app(chars, cons(0, nil)))
*/
{
    StringArray out;
    char *current;
    int level;
    int cur_len;
    int cur_cap;
    int out_cap;
    int i;

    out.data = 0;
    out.size = 0;
    current = 0;
    level = 0;
    cur_len = 0;
    cur_cap = 0;
    out_cap = 0;

    for (i = 0; paren_string[i] != '\0'; i++) {
        char chr = paren_string[i];
        if (chr != '(' && chr != ')') {
            continue;
        }

        if (cur_len + 2 > cur_cap) {
            int new_cap = cur_cap == 0 ? 16 : cur_cap * 2;
            char *tmp = (char *)realloc(current, new_cap);
            if (tmp == 0) {
                free(current);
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
                if (out.size == out_cap) {
                    int new_cap = out_cap == 0 ? 4 : out_cap * 2;
                    char **tmp = (char **)realloc(out.data, new_cap * sizeof(char *));
                    if (tmp == 0) {
                        free(current);
                        return out;
                    }
                    out.data = tmp;
                    out_cap = new_cap;
                }
                out.data[out.size] = (char *)malloc(cur_len + 1);
                if (out.data[out.size] == 0) {
                    free(current);
                    return out;
                }
                memcpy(out.data[out.size], current, cur_len + 1);
                out.size += 1;
                cur_len = 0;
                if (current != 0) {
                    current[0] = '\0';
                }
            }
        }
    }

    free(current);
    return out;
}
