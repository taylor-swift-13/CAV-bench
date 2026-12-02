/*@ function [rec] (integer) sum_to(map<integer,integer> a, integer k) {
    k <= 0 ? 0 : sum_to(a,k-1)+a[k-1]
}
function [rec] (boolean) mirror_from(map<integer,integer> a, integer k, integer n) {
    k >= n ? true : a[k] == a[n-1-k] && mirror_from(a,k+1,n)
} @*/
int p072_will_it_fly(int *q, int q_size, int w)
/*@ requires 0 <= q_size && q_size < 2147483647;
    take A = each (integer k; 0 <= k && k < q_size) { RW<int>(array_shift<int>(q,k)) };
    each (integer k; 0<=k && k<q_size) { -2147483648 <= A[k] && A[k] <= 2147483647 };
    each (integer k; 0<=k && k<=q_size) { -2147483648 <= sum_to(A,k) && sum_to(A,k) <= 2147483647 };
    ensures take B = each (integer k; 0 <= k && k < q_size) { RW<int>(array_shift<int>(q,k)) };
    each (integer k; 0<=k && k<q_size) { B[k]==A[k] };
    return == ((mirror_from(A,0,q_size) && sum_to(A,q_size)<=w) ? 1 : 0);
@*/
{
    int s = 0;
    int i;

    
    /*@ unfold sum_to(A,0); @*/
    for (i = 0; i < q_size; i++)
    /*@ inv {q} unchanged; {q_size} unchanged; {w} unchanged;
        take B = each (integer k; 0 <= k && k < q_size) { RW<int>(array_shift<int>(q,k)) }; B == A;
        0 <= i && i <= q_size; s == sum_to(A,i);
        mirror_from(A,0,q_size) == mirror_from(A,i,q_size);
    @*/
    {
        /*@ unfold mirror_from(A,i,q_size); @*/
        /*@ unfold sum_to(A,i+1); @*/
        /*@ split_case i == q_size-1-i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ focus RW<int>, q_size-1-i; @*/
        /*@ instantiate i; @*/
        /*@ instantiate q_size-1-i; @*/
        /*@ instantiate i+1; @*/
        if (q[i] != q[q_size - 1 - i]) return 0;
        s += q[i];
    }
    /*@ unfold mirror_from(A,i,q_size); @*/
    if (s > w) return 0;
    return 1;
}
