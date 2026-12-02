/*@ logic integer val(integer k, integer x) =
    k%3==0 ? x*x : (k%4==0 ? x*x*x : x);
    logic integer prefix{L}(int *a,integer k) =
    k<=0 ? 0 : prefix(a,k-1)+val(k-1,a[k-1]); */
/*@ requires 0<=lst_size<2147483647;
    requires \valid(lst+(0..lst_size-1)) && \initialized(lst+(0..lst_size-1));
    requires \forall integer k; 0<=k<lst_size ==>
        -2147483648<=lst[k]*lst[k]<=2147483647 && -2147483648<=lst[k]*lst[k]*lst[k]<=2147483647;
    requires \forall integer k; 0<=k<=lst_size ==> -2147483648<=prefix(lst,k)<=2147483647;
    assigns \nothing;
    ensures \result==prefix(lst,lst_size);
*/
int p142_sum_squares(int* lst, int lst_size)
{
    int sum = 0;
    int i;
    /*@ loop invariant 0<=i<=lst_size && sum==prefix(lst,i);
        loop assigns i,sum; loop variant lst_size-i; */
    for (i = 0; i < lst_size; i++) {
        /*@ assert prefix(lst,i+1)==prefix(lst,i)+val(i,lst[i]); */
        if (i % 3 == 0) sum += lst[i] * lst[i];
        else if (i % 4 == 0) sum += lst[i] * lst[i] * lst[i];
        else sum += lst[i];
    }
    return sum;
}
