/*@ function [rec] (boolean) no_div(integer n,integer i) {
    i*i>n ? true : rem(n,i)!=0 && no_div(n,i+1)
} @*/
int p127_intersection(int* interval1, int interval1_size, int* interval2, int interval2_size)
/*@ requires interval1_size==2; interval2_size==2;
    take A = each (integer k; 0<=k && k<2) { RW<int>(array_shift<int>(interval1,k)) }; -1000000000<=A[0] && A[0]<=A[1] && A[1]<=1000000000;
    take B = each (integer k; 0<=k && k<2) { RW<int>(array_shift<int>(interval2,k)) }; -1000000000<=B[0] && B[0]<=B[1] && B[1]<=1000000000;
    let length=((A[1]<B[1] ? A[1] : B[1])-(A[0]>B[0] ? A[0] : B[0]));
    ensures return==((length>=2 && no_div(length,2)) ? 1 : 0);
    take X = each (integer k; 0<=k && k<2) { RW<int>(array_shift<int>(interval1,k)) }; X[0]==A[0] && X[1]==A[1];
        take Y = each (integer k; 0<=k && k<2) { RW<int>(array_shift<int>(interval2,k)) }; Y[0]==B[0] && Y[1]==B[1];
@*/
{
    /*@ focus RW<int>, 0; @*/
    /*@ focus RW<int>, 1; @*/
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
    for (i = 2; i * i <= l; i++)
    /*@ inv {interval1} unchanged; {interval2} unchanged;
        take X = each (integer k; 0<=k && k<2) { RW<int>(array_shift<int>(interval1,k)) }; X[0]==A[0] && X[1]==A[1];
        take Y = each (integer k; 0<=k && k<2) { RW<int>(array_shift<int>(interval2,k)) }; Y[0]==B[0] && Y[1]==B[1];
        2<=i && i<=44722; 2<=l && l==length; no_div(l,2)==no_div(l,i);
    @*/
    {
        /*@ unfold no_div(l,i); @*/
        if (l % i == 0) return 0;
    }
    /*@ unfold no_div(l,i); @*/
    return 1;
}
