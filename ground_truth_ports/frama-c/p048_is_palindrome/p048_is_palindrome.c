#include <__fc_string_axiomatic.h>
/*@ requires 0 <= strlen(str) < 2147483647;
    requires \valid(str+(0..strlen(str)));
    requires \initialized(str+(0..strlen(str)));
    requires str[strlen(str)] == 0;
    requires \forall integer j; 0 <= j < strlen(str) ==> str[j] != 0;
    assigns \nothing;
    ensures \result == strlen(str);
*/
int strlen(char *str);
/*@ requires 0 <= strlen(text) < 2147483647;
    requires \valid(text+(0..strlen(text)));
    requires \initialized(text+(0..strlen(text)));
    requires text[strlen(text)] == 0;
    requires \forall integer j; 0 <= j < strlen(text) ==> text[j] != 0;
    requires \forall integer j; 0 <= j < strlen(text) ==> 0 <= text[j] <= 127;
    assigns \nothing;
    ensures (\result == 1) <==> (\forall integer k; 0 <= k < strlen(text)-1-k ==> text[k] == text[strlen(text)-1-k]);
*/
int p048_is_palindrome(char *text)
{
    int i = 0;
    int j = strlen(text) ;

    if (j == 0) {
        return 1;
    }

    j = j - 1;
    
    /*@ loop invariant 0 <= i <= strlen(text) && -1 <= j < strlen(text);
        loop invariant j == strlen(text)-1-i;
        loop invariant \forall integer k; 0 <= k < i ==> text[k] == text[strlen(text)-1-k];
        loop assigns i,j;
        loop variant j-i;
    */
    while (i < j) {
        if (text[i] != text[j]) {
            return 0;
        }
        i = i + 1;
        j = j - 1;
    }
    return 1;
}
