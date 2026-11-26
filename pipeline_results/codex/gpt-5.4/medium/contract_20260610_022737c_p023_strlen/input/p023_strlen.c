#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p023_strlen(char *str)
/*@ With l n
    Require
        0 <= n && n < INT_MAX &&
        Zlength(l) == n &&
        (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
        store_string(str, l)
    Ensure
        __return == n &&
        Zlength(l) == n &&
        (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
        store_string(str, l)
*/
{
    int i = 0;

    while (1) {
        if (str[i] == 0) {
            break;
        }
        i++;
    }

    return i;
}
