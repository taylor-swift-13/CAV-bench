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
/*@ logic integer step(integer x) = x == 40 ? 1 : (x == 41 ? -1 : 0);
    logic integer balance{L}(char *p, integer k) =
        k <= 0 ? 0 : balance(p,k-1)+step(p[k-1]);
*/
/*@ requires 0 <= strlen(brackets) < 2147483647;
    requires \valid(brackets+(0..strlen(brackets)));
    requires \initialized(brackets+(0..strlen(brackets)));
    requires brackets[strlen(brackets)] == 0;
    requires \forall integer j; 0 <= j < strlen(brackets) ==> brackets[j] != 0;
    requires \forall integer j; 0 <= j < strlen(brackets) ==> 0 <= brackets[j] <= 127;
    requires \forall integer k; 0 <= k < strlen(brackets) ==> brackets[k]==40 || brackets[k]==41;
    assigns \nothing;
    ensures (\result == 1) <==> (balance(brackets,strlen(brackets)) == 0 && (\forall integer k; 0 < k <= strlen(brackets) ==> balance(brackets,k) >= 0));
*/
int p061_correct_bracketing(char *brackets)
{
    int level = 0;
    int n = strlen(brackets) ;
    int i;
    
    /*@ loop invariant n == strlen(brackets) && 0 <= i <= n;
        loop invariant 0 <= level <= i && level == balance(brackets,i);
        loop invariant \forall integer k; 0 < k <= i ==> balance(brackets,k) >= 0;
        loop assigns i,level;
        loop variant n-i;
    */
    for (i = 0; i < n; i++) {
        /*@ assert balance(brackets,i+1) == balance(brackets,i)+step(brackets[i]); */
        if (brackets[i] == 40) {
            level = level + 1;
        } else if (brackets[i] == 41) {
            level = level - 1;
        }
        /*@ assert level == balance(brackets,i+1); */
        if (level < 0) {
            return 0;
        }
    }
    if (level != 0) {
        return 0;
    }
    return 1;
}
