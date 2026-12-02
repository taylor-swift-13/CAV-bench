/*@ requires 0 < a && 0 < b;
    assigns \nothing;
    ensures 0 < \result && \old(a) % \result == 0 && \old(b) % \result == 0;
    ensures \forall integer d; 0 < d && \old(a)%d==0 && \old(b)%d==0 ==> d <= \result;
*/
int greatest_common_divisor(int a, int b)
{
    int out,m;
    
    /*@ loop invariant 0 < a && 0 < b;
        loop invariant \forall integer d; 0<d ==>
            ((a%d==0 && b%d==0) <==> (\at(a,Pre)%d==0 && \at(b,Pre)%d==0));
        loop assigns a,b,m;
        loop variant a+b;
    */
    while (1){
        if (a<b)
        {
            m=a;a=b;b=m;
        }
        a=a%b;
        if (a==0) return b;
    }
}
