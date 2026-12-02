/*@ logic integer sum_to{L}(int *a, integer k) =
    k <= 0 ? 0 : sum_to(a,k-1)+a[k-1]; */
/*@ requires 0 <= q_size < 2147483647;
    requires \valid(q+(0..q_size-1)) && \initialized(q+(0..q_size-1));
    requires \forall integer k; 0 <= k <= q_size ==> -2147483648 <= sum_to(q,k) <= 2147483647;
    assigns \nothing;
    ensures \result == 0 || \result == 1;
    ensures (\result == 1) <==> (sum_to(q,q_size)<=w &&
        (\forall integer k; 0 <= k < q_size ==> q[k] == q[q_size-1-k]));
*/
int p072_will_it_fly(int *q, int q_size, int w)
{
    int s = 0;
    int i;

    
    /*@ loop invariant 0 <= i <= q_size && s == sum_to(q,i);
        loop invariant \forall integer k; 0 <= k < i ==> q[k] == q[q_size-1-k];
        loop assigns i,s;
        loop variant q_size-i;
    */
    for (i = 0; i < q_size; i++) {
        /*@ assert sum_to(q,i+1)==sum_to(q,i)+q[i]; */
        if (q[i] != q[q_size - 1 - i]) return 0;
        s += q[i];
    }
    if (s > w) return 0;
    return 1;
}
