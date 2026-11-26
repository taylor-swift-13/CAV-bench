#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p077_iscuber(int a)
/*@ Require
      -2146689000 <= a && a <= 2146689000 && emp
    Ensure
      0 <= __return && __return <= 1 &&
      (__return == 1 =>
        ((0 <= a && exists i, 0 <= i && i * i * i == a) ||
         (a < 0 && exists i, 0 <= i && i * i * i == -a))) &&
      (__return == 0 =>
        ((0 <= a && (forall (i: Z), 0 <= i => i * i * i != a)) ||
         (a < 0 && (forall (i: Z), 0 <= i => i * i * i != -a)))) &&
      emp
 */
{
    int abs_a = a < 0 ? -a : a;

    for (int i = 0; i * i * i <= abs_a; i++) {
        if (i * i * i == abs_a) {
            return 1;
        }
    }
    return 0;
}
