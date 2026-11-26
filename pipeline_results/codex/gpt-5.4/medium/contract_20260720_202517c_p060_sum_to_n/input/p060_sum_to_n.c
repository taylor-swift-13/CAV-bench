#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p060_sum_to_n(int n)
/*@ Require 0 <= n && n <= 46340
    Ensure __return == n * (n + 1) / 2
*/
{
    return n * (n + 1) / 2;
}
