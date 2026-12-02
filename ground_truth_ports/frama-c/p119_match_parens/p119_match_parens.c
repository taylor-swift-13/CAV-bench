#include <__fc_string_axiomatic.h>
/*@ requires 0 <= strlen(s) < 2147483647;
    requires \valid(s+(0..strlen(s)));
    requires \initialized(s+(0..strlen(s)));
    requires s[strlen(s)] == 0;
    requires \forall integer j; 0 <= j < strlen(s) ==> s[j] != 0;
    assigns \nothing;
    ensures \result == strlen(s);
*/
int strlen(char *s);
/*@ logic integer level{L}(char * a,integer k) =
    k<=0 ? 0 : level(a,k-1)+(a[k-1]==40 ? 1 : -1); */
/*@ logic integer good{L}(char * a,integer k,integer start) =
    k<=0 ? 1 : ((good(a,k-1,start)==1 && start+level(a,k)>=0) ? 1 : 0); */
/*@ requires 0<=strlen(s1) && 0<=strlen(s2) && strlen(s1)+strlen(s2)<2147483647;
    requires \valid(s1+(0..strlen(s1))) && \initialized(s1+(0..strlen(s1)));
    requires s1[strlen(s1)]==0;
    requires \forall integer j; 0<=j<strlen(s1) ==> (s1[j]==40 || s1[j]==41);
    requires \valid(s2+(0..strlen(s2))) && \initialized(s2+(0..strlen(s2)));
    requires s2[strlen(s2)]==0;
    requires \forall integer j; 0<=j<strlen(s2) ==> (s2[j]==40 || s2[j]==41);
    requires \separated(s1+(0..strlen(s1)),s2+(0..strlen(s2)));
    assigns \nothing;
    ensures (\result==1) <==> (level(s1,strlen(s1))+level(s2,strlen(s2))==0 && ((good(s1,strlen(s1),0)==1 && good(s2,strlen(s2),level(s1,strlen(s1)))==1) || (good(s2,strlen(s2),0)==1 && good(s1,strlen(s1),level(s2,strlen(s2)))==1)));
*/
int p119_match_parens(char *s1, char *s2)
{
    int i;
    int count = 0;
    int can = 1;
    int n1 = strlen(s1) ;
    int n2 = strlen(s2) ;
    /*@ loop invariant n1==strlen(s1) && n2==strlen(s2) && 0<=i && i<=strlen(s1) && count==0+level(s1,i) && -(0+i)<=count && count<=0+i && can==((1==1 && good(s1,i,0)==1) ? 1 : 0);
        loop assigns i,count,can; loop variant strlen(s1)-i; */
    for (i = 0; i < n1; i++) {
        /*@ assert level(s1,i+1)==level(s1,i)+(s1[i]==40 ? 1 : -1); */
        /*@ assert good(s1,i+1,0)==((good(s1,i,0)==1 && 0+level(s1,i+1)>=0) ? 1 : 0); */
        if (s1[i] == 40) {
            count += 1;
        } else if (s1[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }
    /*@ loop invariant n1==strlen(s1) && n2==strlen(s2) && 0<=i && i<=strlen(s2) && count==level(s1,strlen(s1))+level(s2,i) && -(strlen(s1)+i)<=count && count<=strlen(s1)+i && can==((good(s1,strlen(s1),0)==1 && good(s2,i,level(s1,strlen(s1)))==1) ? 1 : 0);
        loop assigns i,count,can; loop variant strlen(s2)-i; */
    for (i = 0; i < n2; i++) {
        /*@ assert level(s2,i+1)==level(s2,i)+(s2[i]==40 ? 1 : -1); */
        /*@ assert good(s2,i+1,level(s1,strlen(s1)))==((good(s2,i,level(s1,strlen(s1)))==1 && level(s1,strlen(s1))+level(s2,i+1)>=0) ? 1 : 0); */
        if (s2[i] == 40) {
            count += 1;
        } else if (s2[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }
    if (count != 0) return 0;
    if (can == 1) return 1;
    count = 0;
    can = 1;
    /*@ loop invariant n1==strlen(s1) && n2==strlen(s2) && 0<=i && i<=strlen(s2) && count==0+level(s2,i) && -(0+i)<=count && count<=0+i && can==((1==1 && good(s2,i,0)==1) ? 1 : 0) && level(s1,strlen(s1))+level(s2,strlen(s2))==0 && !(good(s1,strlen(s1),0)==1 && good(s2,strlen(s2),level(s1,strlen(s1)))==1);
        loop assigns i,count,can; loop variant strlen(s2)-i; */
    for (i = 0; i < n2; i++) {
        /*@ assert level(s2,i+1)==level(s2,i)+(s2[i]==40 ? 1 : -1); */
        /*@ assert good(s2,i+1,0)==((good(s2,i,0)==1 && 0+level(s2,i+1)>=0) ? 1 : 0); */
        if (s2[i] == 40) {
            count += 1;
        } else if (s2[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }
    /*@ loop invariant n1==strlen(s1) && n2==strlen(s2) && 0<=i && i<=strlen(s1) && count==level(s2,strlen(s2))+level(s1,i) && -(strlen(s2)+i)<=count && count<=strlen(s2)+i && can==((good(s2,strlen(s2),0)==1 && good(s1,i,level(s2,strlen(s2)))==1) ? 1 : 0) && level(s1,strlen(s1))+level(s2,strlen(s2))==0 && !(good(s1,strlen(s1),0)==1 && good(s2,strlen(s2),level(s1,strlen(s1)))==1);
        loop assigns i,count,can; loop variant strlen(s1)-i; */
    for (i = 0; i < n1; i++) {
        /*@ assert level(s1,i+1)==level(s1,i)+(s1[i]==40 ? 1 : -1); */
        /*@ assert good(s1,i+1,level(s2,strlen(s2)))==((good(s1,i,level(s2,strlen(s2)))==1 && level(s2,strlen(s2))+level(s1,i+1)>=0) ? 1 : 0); */
        if (s1[i] == 40) {
            count += 1;
        } else if (s1[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }
    if (can == 1) return 1;
    return 0;
}
