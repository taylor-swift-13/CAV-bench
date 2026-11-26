#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"

/*@ Extern Coq (store_string : Z -> list Z -> Assertion)
               (valid_string : list Z -> Prop)
               (c_string : list Z -> list Z)
               (string_length : list Z -> Z)
               (strcmp_result : list Z -> list Z -> Z -> Prop)
               (planet_between_rows_148 : list Z -> list Z -> list (list Z))
*/
/*@ Import Coq Require Import SimpleC.StdLib.string_lib */
/*@ Import Coq Require Import p148_bf */

typedef struct {
    const char **data;
    int size;
} StrArray;

static const char *p148_planets[8] = {"Mercury", "Venus", "Earth", "Mars",
                                      "Jupiter", "Saturn", "Uranus", "Neptune"};
static const char *p148_out_buf[8];

int strcmp(const char *s1, const char *s2)
/*@ With str1 str2
    Require valid_string(str1) &&
            valid_string(str2) &&
            string_length(str1) < INT_MAX &&
            string_length(str2) < INT_MAX &&
            store_string(s1, str1) *
            store_string(s2, str2)
    Ensure strcmp_result(str1, str2, __return) &&
           store_string(s1, str1) *
           store_string(s2, str2)
*/;

StrArray p148_bf(const char *planet1, const char *planet2)
/*@ With name1 name2
    Require valid_string(name1) &&
            valid_string(name2) &&
            string_length(name1) < INT_MAX &&
            string_length(name2) < INT_MAX &&
            store_string(planet1, name1) *
            store_string(planet2, name2)
    Ensure exists rows data_ptr,
             rows == planet_between_rows_148(name1, name2) &&
             Zlength(rows) <= 6 &&
             data_ptr != 0 &&
             store(&(__return->data), char **, data_ptr) *
             store(&(__return->size), int, Zlength(rows)) *
             CharPtrArray2::full(data_ptr, Zlength(rows), rows) *
             store_string(planet1, name1) *
             store_string(planet2, name2)
*/
{
    StrArray out;
    int pos1 = -1;
    int pos2 = -1;
    int m;

    out.data = p148_out_buf;
    out.size = 0;
    for (m = 0; m < 8; m++) {
        if (strcmp(p148_planets[m], planet1) == 0) {
            pos1 = m;
        }
        if (strcmp(p148_planets[m], planet2) == 0) {
            pos2 = m;
        }
    }
    if (pos1 == -1 || pos2 == -1) {
        return out;
    }
    if (pos1 > pos2) {
        m = pos1;
        pos1 = pos2;
        pos2 = m;
    }
    for (m = pos1 + 1; m < pos2; m++) {
        out.data[out.size++] = p148_planets[m];
    }
    return out;
}
