/*
Evaluate whether the given number n can be written as the sum of exactly 4
positive even numbers.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p138_is_equal_to_sum_even(int n)
/*@ Require
        INT_MIN <= n && n <= INT_MAX && emp
    Ensure
        ((__return == 1 &&
          8 <= n@pre &&
          n@pre % 2 == 0) ||
         (__return == 0 &&
          (n@pre < 8 || n@pre % 2 != 0))) &&
        emp
*/
{
    if (n % 2 == 0 && n >= 8) return 1;
    return 0;
}
