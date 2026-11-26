#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"
#include "string.h"

/*@ Extern Coq (p001_input_groups : list Z -> list (list Z) -> Prop)
               (p001_rows_of_groups : list (list Z) -> list (list Z)) */
/*@ Import Coq Require Import p001_separate_paren_groups */

typedef struct {
    char **data;
    int size;
} StringArray;

char **p001_alloc_ptr_array(int n)
/*@ Require 0 < n && n < INT_MAX
    Ensure PtrArray::undef_full(__return, n)
*/;

char *p001_alloc_char_array(int n)
/*@ Require 0 < n && n < INT_MAX
    Ensure CharArray::undef_full(__return, n)
*/;

StringArray p001_make_result(char **data, int size)
/*@ Require 0 <= size && size < INT_MAX
    Ensure store(&(__return->data), char **, data) *
           store(&(__return->size), int, size)
*/
{
    StringArray out;

    out.data = data;
    out.size = size;
    return out;
}

StringArray p001_separate_paren_groups(char *paren_string)
/*@ With input groups
    Require
      valid_string(input) &&
      string_length(input) + 1 < INT_MAX &&
      p001_input_groups(input, groups) &&
      Zlength(groups) < INT_MAX &&
      (forall (k: Z),
        (0 <= k && k < Zlength(groups)) =>
          Zlength(Znth(k, groups, nil)) + 1 < INT_MAX) &&
      store_string(paren_string, input)
    Ensure
      p001_input_groups(input, groups) &&
      store_string(paren_string, input) *
      store(&(__return->size), int, Zlength(groups)) *
      ((Zlength(groups) == 0 &&
        store(&(__return->data), char **, 0)) ||
       (0 < Zlength(groups) &&
        exists data,
          store(&(__return->data), char **, data) *
          CharPtrArray2::full(data, Zlength(groups), p001_rows_of_groups(groups))))
*/
{
    int input_len;
    int i;
    int group_count;
    int level;
    char **out_data;
    int group_idx;

    input_len = strlen(paren_string);
    group_count = 0;
    level = 0;

    for (i = 0; i < input_len; i++) {
        char chr = paren_string[i];

        if (chr == '(') {
            level += 1;
        } else if (chr == ')') {
            level -= 1;
            if (level == 0) {
                group_count += 1;
            }
        }
    }

    if (group_count == 0) {
        return p001_make_result((char **)0, 0);
    }

    out_data = p001_alloc_ptr_array(group_count);
    group_idx = 0;
    i = 0;

    while (i < input_len) {
        int group_begin;
        int group_end;
        int group_len;
        char *group;
        int src;
        int dst;

        while (i < input_len && paren_string[i] == ' ') {
            i++;
        }
        if (i >= input_len) {
            break;
        }

        group_begin = i;
        group_len = 0;
        level = 0;

        do {
            char chr = paren_string[i];

            if (chr == '(') {
                level += 1;
                group_len += 1;
            } else if (chr == ')') {
                level -= 1;
                group_len += 1;
            }
            i++;
        } while (i < input_len && level > 0);

        group_end = i;
        group = p001_alloc_char_array(group_len + 1);
        dst = 0;

        for (src = group_begin; src < group_end; src++) {
            char chr = paren_string[src];

            if (chr == '(' || chr == ')') {
                group[dst] = chr;
                dst += 1;
            }
        }
        group[dst] = '\0';
        out_data[group_idx] = group;
        group_idx += 1;
    }

    return p001_make_result(out_data, group_idx);
}
