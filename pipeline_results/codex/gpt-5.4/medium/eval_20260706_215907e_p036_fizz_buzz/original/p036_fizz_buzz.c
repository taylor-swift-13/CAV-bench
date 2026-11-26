#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import p036_fizz_buzz */

/*@ Extern Coq (fizz_buzz_count_36 : Z -> Z) */

int p036_fizz_buzz(int n)
/*@ Require 0 <= fizz_buzz_count_36(n) && fizz_buzz_count_36(n) <= INT_MAX
    Ensure __return == fizz_buzz_count_36(n)
*/
{
    int count = 0;

    for (int i = 0; i < n; i++) {
        if (i % 11 == 0 || i % 13 == 0) {
            int q = i;

            while (q > 0) {
                if (q % 10 == 7) {
                    count += 1;
                }
                q = q / 10;
            }
        }
    }
    return count;
}
