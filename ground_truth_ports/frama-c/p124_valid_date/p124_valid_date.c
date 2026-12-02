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
/*@ logic integer date_char(integer i,integer c) =
    i==2 || i==5 ? (c==45 ? 1 : 0) : (48<=c && c<=57 ? 1 : 0); */
/*@ logic integer days(integer m) =
    m==2 ? 29 : ((m==4 || m==6 || m==9 || m==11) ? 30 : 31); */
/*@ logic integer two{L}(char* a,integer k) =
    (a[k]-48)*10+(a[k+1]-48); */
/*@ logic integer format_from{L}(char* a,integer k) =
    k>=10 ? 1 : (date_char(k,a[k])==1 ? format_from(a,k+1) : 0); */
/*@ requires 0<=strlen(date)<2147483647;
    requires \valid(date+(0..strlen(date))) && \initialized(date+(0..strlen(date)));
    requires date[strlen(date)]==0;
    requires \forall integer k; 0<=k<strlen(date) ==> 0<date[k] && date[k]<=127;
    assigns \nothing;
    ensures (\result==1) <==> (strlen(date)==10 && format_from(date,0)==1 && 1<=two(date,0) && two(date,0)<=12 && 1<=two(date,3) && two(date,3)<=days(two(date,0)));
*/
int p124_valid_date(char *date)
{
    int i;
    int n = strlen(date) ;
    if (n != 10) {
        return 0;
    }
    /*@ loop invariant n==strlen(date) && 0<=i && i<=10 && n==10 && format_from(date,0)==format_from(date,i);
        loop assigns i; loop variant 10-i; */
    for (i = 0; i < 10; i++) {
        /*@ assert format_from(date,i)==(date_char(i,date[i])==1 ? format_from(date,i+1) : 0); */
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
