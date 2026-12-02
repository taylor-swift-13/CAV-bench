/*@ predicate prime_len(integer n) =
    2<=n && (\forall integer d; 2<=d && d*d<=n ==> n%d!=0); */
/*@ requires interval1_size==2 && interval2_size==2;
    requires \valid(interval1+(0..1)) && \initialized(interval1+(0..1));
    requires \valid(interval2+(0..1)) && \initialized(interval2+(0..1));
    requires \separated(interval1+(0..1),interval2+(0..1));
    requires -1000000000<=interval1[0]<=interval1[1]<=1000000000;
    requires -1000000000<=interval2[0]<=interval2[1]<=1000000000;
    assigns \nothing;
    ensures \result==0 || \result==1;
    ensures (\result==1) <==> prime_len(((interval1[1]<interval2[1] ? interval1[1] : interval2[1])-(interval1[0]>interval2[0] ? interval1[0] : interval2[0])));
*/
int p127_intersection(int* interval1, int interval1_size, int* interval2, int interval2_size)
{
    int s1 = interval1[0];
    int e1 = interval1[1];
    int s2 = interval2[0];
    int e2 = interval2[1];
    int inter1;
    int inter2;
    if (s1 > s2) {
        inter1 = s1;
    } else {
        inter1 = s2;
    }
    if (e1 < e2) {
        inter2 = e1;
    } else {
        inter2 = e2;
    }
    int l = inter2 - inter1;
    if (l < 2) return 0;
    int i;
    /*@ loop invariant 2<=i<=44722 && (\forall integer d; 2<=d<i ==> l%d!=0);
        loop assigns i; loop variant l-i; */
    for (i = 2; i * i <= l; i++) {
        
        if (l % i == 0) return 0;
    }
    return 1;
}
