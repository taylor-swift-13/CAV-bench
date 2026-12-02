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
/*@ logic integer fold_case(integer c) =
    65<=c && c<=90 ? c+32 : c; */
/*@ logic integer was_seen{L}(char* a,integer k,integer c) =
    k<=0 ? 0 : (fold_case(a[k-1])==c ? 1 : was_seen(a,k-1,c)); */
/*@ logic integer unique_count{L}(char* a,integer k) =
    k<=0 ? 0 : unique_count(a,k-1)+(was_seen(a,k-1,fold_case(a[k-1]))==0 ? 1 : 0); */
/*@ requires 0<=strlen(str)<2147483647;
    requires \valid(str+(0..strlen(str))) && \initialized(str+(0..strlen(str)));
    requires str[strlen(str)]==0;
    requires \forall integer k; 0<=k<strlen(str) ==> 0<str[k] && str[k]<=127;
    assigns \nothing;
    ensures \result==unique_count(str,strlen(str));
*/
int p016_count_distinct_characters(char *str)
{
    int n = strlen(str) ;
    int count = 0;
    int i;
    /*@ loop invariant n==strlen(str) && 0<=i && i<=n && 0<=count && count<=i && count==unique_count(str,i);
        loop assigns i,count; loop variant n-i; */
    for (i = 0; i < n; i++) {
        /*@ assert unique_count(str,i+1)==count+(was_seen(str,i,fold_case(str[i]))==0 ? 1 : 0); */
        int c = str[i];
        int seen = 0;
        int j;
        if (c >= 65 && c <= 90) {
            c = c + 32;
        }
        /*@ loop invariant n==strlen(str) && 0<=i && i<=n && 0<=count && count<=i && count==unique_count(str,i) && i<n && 0<=j && j<=i && c==fold_case(str[i]) && seen==was_seen(str,j,c) && unique_count(str,i+1)==count+(was_seen(str,i,fold_case(str[i]))==0 ? 1 : 0);
        loop assigns j,seen; loop variant i-j; */
    for (j = 0; j < i; j++) {
            /*@ assert was_seen(str,j+1,c)==(fold_case(str[j])==c ? 1 : seen); */
            int d = str[j];
            if (d >= 65 && d <= 90) {
                d = d + 32;
            }
            if (d == c) {
                seen = 1;
            }
        }
        if (seen == 0) {
            count = count + 1;
        }
    }
    return count;
}
