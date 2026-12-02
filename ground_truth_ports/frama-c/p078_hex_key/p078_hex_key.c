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
/*@ logic integer contribution(integer k, integer x) = (x == 50 || x == 51 || x == 53 || x == 55 || x == 66 || x == 68) ? 1 : 0;
    logic integer prefix{L}(char *p, integer k) =
        k <= 0 ? 0 : prefix(p,k-1) + contribution(k-1,p[k-1]);
*/
/*@ requires 0 <= strlen(num) < 2147483647;
    requires \valid(num+(0..strlen(num)));
    requires \initialized(num+(0..strlen(num)));
    requires num[strlen(num)] == 0;
    requires \forall integer j; 0 <= j < strlen(num) ==> num[j] != 0;
    requires \forall integer j; 0 <= j < strlen(num) ==> 0 <= num[j] <= 127;
    assigns \nothing;
    ensures \result == prefix(num,strlen(num));
*/
int p078_hex_key(char *num)
{
    int out = 0;
    int n = strlen(num) ;
    int i;
    /*@ loop invariant n == strlen(num) && 0 <= i <= n;
        loop invariant out == prefix(num,i);
        loop invariant 0 <= out <= i;
        loop assigns i,out;
        loop variant n-i;
    */
    for (i = 0; i < n; i++) {
        /*@ assert prefix(num,i+1) == prefix(num,i) + contribution(i,num[i]); */
        if (num[i] == 50 || num[i] == 51 || num[i] == 53 ||
            num[i] == 55 || num[i] == 66 || num[i] == 68) {
            out = out + 1;
        }
    }
    return out;
}
