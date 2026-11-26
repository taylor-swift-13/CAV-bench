#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
      (p111_histogram_pre : list Z -> Prop)
      (p111_histogram_spec : list Z -> list Z -> list Z -> Prop)
 */
/*@ Import Coq Require Import humaneval.p111_histogram */

typedef struct {
    char* keys;
    int* values;
    int size;
} CharIntMap;

CharIntMap p111_histogram(const char* test)
/*@ With str
    Require
      valid_string(str) &&
      string_length(str) < INT_MAX &&
      p111_histogram_pre(str) &&
      store_string(test, str)
    Ensure
      store_string(test, str)
*/
{
    int count[256] = {0};
    CharIntMap out;
    int max = 0;

    out.keys = (char*)malloc(256 * sizeof(char));
    out.values = (int*)malloc(256 * sizeof(int));
    out.size = 0;
    if (out.keys == 0 || out.values == 0) {
        free(out.keys);
        free(out.values);
        out.keys = 0;
        out.values = 0;
        out.size = 0;
        return out;
    }

    for (int i = 0; test[i] != '\0'; ++i) {
        if (test[i] != ' ') {
            unsigned char ch = (unsigned char)test[i];
            count[ch] += 1;
            if (count[ch] > max) {
                max = count[ch];
            }
        }
    }

    for (int ch = 0; ch < 256; ++ch) {
        if (count[ch] == max && max > 0) {
            out.keys[out.size] = (char)ch;
            out.values[out.size] = count[ch];
            out.size += 1;
        }
    }
    return out;
}
