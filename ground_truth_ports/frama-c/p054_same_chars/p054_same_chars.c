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
/*@ predicate member{L}(char* s, integer n,integer c) =
    \exists integer k; 0<=k<n && s[k]==c;
    predicate included{L}(char* a,integer k,char* b,integer m) =
    \forall integer j; 0<=j<k ==> member(b,m,a[j]); */
/*@ requires 0<=strlen(s)<2147483647;
    requires \valid(s+(0..strlen(s))) && \initialized(s+(0..strlen(s)));
    requires s[strlen(s)]==0 && (\forall integer k; 0<=k<strlen(s) ==> s[k]!=0);
    assigns \nothing;
    ensures (\result!=\null) <==> member(s,strlen(s),c);
*/
char *strchr(char *s, int c);
/*@ requires 0<=strlen(s0)<2147483647;
    requires \valid(s0+(0..strlen(s0))) && \initialized(s0+(0..strlen(s0)));
    requires s0[strlen(s0)]==0;
    requires \forall integer k; 0<=k<strlen(s0) ==> 0<s0[k] && s0[k]<=127;
    requires 0<=strlen(s1)<2147483647;
    requires \valid(s1+(0..strlen(s1))) && \initialized(s1+(0..strlen(s1)));
    requires s1[strlen(s1)]==0;
    requires \forall integer k; 0<=k<strlen(s1) ==> 0<s1[k] && s1[k]<=127;
    requires \separated(s0+(0..strlen(s0)),s1+(0..strlen(s1)));
    requires strlen(s0)>0 && strlen(s1)>0;
    assigns \nothing;
    ensures (\result==1) <==> (included(s0,strlen(s0),s1,strlen(s1)) && included(s1,strlen(s1),s0,strlen(s0)));
*/
int p054_same_chars(char *s0, char *s1)
{
    int len0 = strlen(s0) ;
    int len1 = strlen(s1) ;
    int i;
    /*@ loop invariant 0<=i<=len0 && included(s0,i,s1,len1);
        loop assigns i; loop variant len0-i; */
    for (i = 0; i < len0; i++)
    {
        int chr = s0[i];
        char *found = strchr(s1, chr) ;
        if (found == 0) {
            return 0;
        }
    }
    /*@ loop invariant 0<=i<=len1 && included(s1,i,s0,len0);
        loop assigns i; loop variant len1-i; */
    for (i = 0; i < len1; i++)
    {
        int chr = s1[i];
        char *found = strchr(s0, chr) ;
        if (found == 0) {
            return 0;
        }
    }
    return 1;
}
