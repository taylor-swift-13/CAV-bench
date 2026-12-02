#include <__fc_string_axiomatic.h>
/*@ requires 0 <= strlen(str) < 2147483647;
    requires \valid(str+(0..strlen(str)));
    requires \initialized(str+(0..strlen(str)));
    requires str[strlen(str)] == 0;
    requires \forall integer j; 0 <= j < strlen(str) ==> str[j] != 0;
    assigns \nothing;
    ensures \result == strlen(str);
*/
int p023_strlen(char *str)
{
    int i = 0;
    /*@ loop invariant 0 <= i;
        loop invariant i <= strlen(str);
        loop invariant \forall integer j; 0 <= j < i ==> str[j] != 0;
        loop assigns i;
        loop variant 2147483647-i;
    */
    while (1) {
        if (str[i] == 0) {
            break;
        }
        i++;
    }
    return i;
}
