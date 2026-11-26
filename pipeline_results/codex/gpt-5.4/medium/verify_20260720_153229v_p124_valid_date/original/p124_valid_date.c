#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import p124_valid_date */
/*@ Extern Coq (valid_date_result : list Z -> Z -> Prop) */

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int p124_valid_date(char *date)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(date, n + 1, app(l, cons(0, nil)))
    Ensure valid_date_result(l, __return) &&
           CharArray::full(date, n + 1, app(l, cons(0, nil)))
*/
{
    int i;
    int n = strlen(date);
    if (n != 10) {
        return 0;
    }

    for (i = 0; i < 10; i++) {
        if (i == 2 || i == 5) {
            if (date[i] != 45) {
                return 0;
            }
        } else {
            if (date[i] < 48 || date[i] > 57) {
                return 0;
            }
        }
    }

    int mm = (date[0] - 48) * 10 + (date[1] - 48);
    int dd = (date[3] - 48) * 10 + (date[4] - 48);
    if (mm < 1 || mm > 12) {
        return 0;
    }
    if (dd < 1 || dd > 31) {
        return 0;
    }
    if (dd == 31 && (mm == 4 || mm == 6 || mm == 9 || mm == 11 || mm == 2)) {
        return 0;
    }
    if (dd == 30 && mm == 2) {
        return 0;
    }
    return 1;
}
