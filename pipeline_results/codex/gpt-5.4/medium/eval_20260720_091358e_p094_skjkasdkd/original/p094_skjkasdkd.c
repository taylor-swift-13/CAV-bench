#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (is_prime : Z -> Prop) */
/*@ Extern Coq (LargestPrimeValue : Z -> list Z -> Prop) */
/*@ Extern Coq (digit_sum : Z -> Z) */

/*@ Import Coq Require Import SimpleC.EE.humaneval.p094_skjkasdkd */

int p094_skjkasdkd(int *lst, int lst_size)
/*@ With l
    Require 0 <= lst_size && Zlength(l) == lst_size && IntArray::full(lst, lst_size, l)
    Ensure exists p, LargestPrimeValue(p, l) && __return == digit_sum(p) && IntArray::full(lst, lst_size, l)
*/
{
    int largest = 0;
    int i;

    for (i = 0; i < lst_size; i++) {
        if (lst[i] > largest && lst[i] > 1) {
            int x = lst[i];
            int prime = 1;
            int j;

            for (j = 2; j <= x / j; j++) {
                if (x % j == 0) {
                    prime = 0;
                }
            }
            if (prime) {
                largest = x;
            }
        }
    }
    int sum = 0;

    while (largest > 0) {
        sum += largest % 10;
        largest /= 10;
    }
    return sum;
}
