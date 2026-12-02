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
/*@ logic integer prefix_eq{L}(char* a,char* b,integer start,integer j) =
    j<=0 ? 1 : (a[start+j-1]==b[j-1] ? prefix_eq(a,b,start,j-1) : 0);
    logic integer hits{L}(char* a,char* b,integer k,integer m) =
    k<=0 ? 0 : hits(a,b,k-1,m)+(prefix_eq(a,b,k-1,m)==1 ? 1 : 0); */
/*@ requires 0<=strlen(str)<2147483647;
    requires \valid(str+(0..strlen(str))) && \initialized(str+(0..strlen(str)));
    requires str[strlen(str)]==0;
    requires \forall integer k; 0<=k<strlen(str) ==> 0<str[k] && str[k]<=127;
    requires 0<=strlen(substring)<2147483647;
    requires \valid(substring+(0..strlen(substring))) && \initialized(substring+(0..strlen(substring)));
    requires substring[strlen(substring)]==0;
    requires \forall integer k; 0<=k<strlen(substring) ==> 0<substring[k] && substring[k]<=127;
    requires \separated(str+(0..strlen(str)),substring+(0..strlen(substring)));
    assigns \nothing;
    ensures \result==hits(str,substring,(strlen(substring)==0 || strlen(str)<strlen(substring)) ? 0 : strlen(str)-strlen(substring)+1,strlen(substring));
*/
int p018_how_many_times(char *str, char *substring)
{
    int out = 0;
    int i = 0;
    int j = 0;
    int ok = 0;
    int n0 = strlen(str) ;
    int m0 = strlen(substring) ;
    if (n0 == 0) {
        return 0;
    }
    if (m0 == 0) {
        return 0;
    }
    if (m0 > n0) {
        return 0;
    }
    /*@ loop invariant n0==strlen(str) && m0==strlen(substring) && 0<m0<=n0;
        loop invariant 0<=i<=n0-m0+1 && 0<=out<=i && out==hits(str,substring,i,m0);
        loop assigns i,j,ok,out; loop variant n0-m0+1-i; */
    for (i = 0; i <= n0 - m0; i++) {
        /*@ assert hits(str,substring,i+1,m0)==out+(prefix_eq(str,substring,i,m0)==1 ? 1 : 0); */
        ok = 1;
        /*@ loop invariant 0<=j<=m0 && ok==prefix_eq(str,substring,i,j);
            loop assigns j,ok; loop variant m0-j; */
        for (j = 0; j < m0; j++) {
            /*@ assert prefix_eq(str,substring,i,j+1)==(str[i+j]==substring[j] ? ok : 0); */
            if (str[i + j] != substring[j]) {
                ok = 0;
            }
        }
        if (ok == 1) {
            out += 1;
        }
    }
    return out;
}
