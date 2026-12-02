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
/*@ logic integer decimal_at{L}(char *s,integer lo,integer hi) =
    hi<=lo ? 0 : 10*decimal_at(s,lo,hi-1)+s[hi-1]-48; */
/*@ logic integer slash{L}(char *s,integer k) =
    k<=0 ? -1 : (s[k-1]==47 ? k-1 : slash(s,k-1)); */
/*@
    requires 0<slash(x,strlen(x))<strlen(x)<2147483647;
    requires \valid(x+(0..strlen(x))) && \initialized(x+(0..strlen(x)));
    requires x[strlen(x)]==0 && x[slash(x,strlen(x))]==47;
    requires \forall integer q; 0<=q<strlen(x) && q!=slash(x,strlen(x)) ==> 48<=x[q]<=57;
    requires 1<=decimal_at(x,0,slash(x,strlen(x)))<=46340;
    requires \forall integer q; 0<=q<=slash(x,strlen(x)) ==> 0<=decimal_at(x,0,q)<=decimal_at(x,0,slash(x,strlen(x)));
    requires 1<=decimal_at(x,slash(x,strlen(x))+1,strlen(x))<=46340;
    requires \forall integer q; slash(x,strlen(x))+1<=q<=strlen(x) ==> 0<=decimal_at(x,slash(x,strlen(x))+1,q)<=decimal_at(x,slash(x,strlen(x))+1,strlen(x));
    requires 0<slash(n,strlen(n))<strlen(n)<2147483647;
    requires \valid(n+(0..strlen(n))) && \initialized(n+(0..strlen(n)));
    requires n[strlen(n)]==0 && n[slash(n,strlen(n))]==47;
    requires \forall integer q; 0<=q<strlen(n) && q!=slash(n,strlen(n)) ==> 48<=n[q]<=57;
    requires 1<=decimal_at(n,0,slash(n,strlen(n)))<=46340;
    requires \forall integer q; 0<=q<=slash(n,strlen(n)) ==> 0<=decimal_at(n,0,q)<=decimal_at(n,0,slash(n,strlen(n)));
    requires 1<=decimal_at(n,slash(n,strlen(n))+1,strlen(n))<=46340;
    requires \forall integer q; slash(n,strlen(n))+1<=q<=strlen(n) ==> 0<=decimal_at(n,slash(n,strlen(n))+1,q)<=decimal_at(n,slash(n,strlen(n))+1,strlen(n));
    requires \separated(x+(0..strlen(x)),n+(0..strlen(n)));
    assigns \nothing;
    ensures (\result==1) <==> ((decimal_at(x,0,slash(x,strlen(x)))*decimal_at(n,0,slash(n,strlen(n))))%(decimal_at(x,slash(x,strlen(x))+1,strlen(x))*decimal_at(n,slash(n,strlen(n))+1,strlen(n)))==0);
*/
int p144_simplify(char *x, char *n)
{
    int a = 0;
    int b = 0;
    int c = 0;
    int d = 0;
    int i;
    int x_len = strlen(x) ;
    /*@ loop invariant 0<=i && i<=slash(x,strlen(x)) && a==decimal_at(x,0,i) && 0<=a && a<=46340;
        loop assigns i,a; loop variant slash(x,strlen(x))-i; */
    for (i = 0; x[i] != 47; i++) {
        /*@ assert decimal_at(x,0,i+1)==10*a+x[i]-48; */
        a = a * 10 + (x[i] - 48);
    }
    i = i + 1;
    /*@ loop invariant slash(x,strlen(x))+1<=i && i<=strlen(x) && b==decimal_at(x,slash(x,strlen(x))+1,i) && 0<=b && b<=46340;
        loop assigns i,b; loop variant strlen(x)-i; */
    for (; i < x_len; i++) {
        /*@ assert decimal_at(x,slash(x,strlen(x))+1,i+1)==10*b+x[i]-48; */
        b = b * 10 + (x[i] - 48);
    }
    int n_len = strlen(n) ;
    /*@ loop invariant 0<=i && i<=slash(n,strlen(n)) && c==decimal_at(n,0,i) && 0<=c && c<=46340;
        loop assigns i,c; loop variant slash(n,strlen(n))-i; */
    for (i = 0; n[i] != 47; i++) {
        /*@ assert decimal_at(n,0,i+1)==10*c+n[i]-48; */
        c = c * 10 + (n[i] - 48);
    }
    i = i + 1;
    /*@ loop invariant slash(n,strlen(n))+1<=i && i<=strlen(n) && d==decimal_at(n,slash(n,strlen(n))+1,i) && 0<=d && d<=46340;
        loop assigns i,d; loop variant strlen(n)-i; */
    for (; i < n_len; i++) {
        /*@ assert decimal_at(n,slash(n,strlen(n))+1,i+1)==10*d+n[i]-48; */
        d = d * 10 + (n[i] - 48);
    }
    int product_num = a * c;
    int product_den = b * d;
    if (product_num % product_den == 0) return 1;
    return 0;
}
