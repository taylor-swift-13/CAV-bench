/*@ function (integer) val(integer k,integer x) {
    rem(k,3)==0 ? x*x : (rem(k,4)==0 ? x*x*x : x)
}
function [rec] (integer) prefix(map<integer,integer> a,integer k) {
    k<=0 ? 0 : prefix(a,k-1)+val(k-1,a[k-1])
} @*/
int p142_sum_squares(int* lst, int lst_size)
/*@ requires 0<=lst_size && lst_size<2147483647;
    take A = each (integer k; 0<=k && k<lst_size) { RW<int>(array_shift<int>(lst,k)) };
    each (integer k; 0<=k && k<lst_size) { -2147483648<=A[k]*A[k] && A[k]*A[k]<=2147483647 &&
        -2147483648<=A[k]*A[k]*A[k] && A[k]*A[k]*A[k]<=2147483647 };
    each (integer k; 0<=k && k<=lst_size) { -2147483648<=prefix(A,k) && prefix(A,k)<=2147483647 };
    each (integer k; 0<=k && k<lst_size) { -2147483648<=A[k] && A[k]<=2147483647 &&
        -2147483648<=prefix(A,k)+val(k,A[k]) && prefix(A,k)+val(k,A[k])<=2147483647 };
    ensures return==prefix(A,lst_size); take B = each (integer k; 0<=k && k<lst_size) { RW<int>(array_shift<int>(lst,k)) }; each (integer k; 0<=k && k<lst_size) { B[k]==A[k] };
@*/
{
    int sum = 0;
    int i;
    /*@ unfold prefix(A,0); @*/
    for (i = 0; i < lst_size; i++)
    /*@ inv {lst} unchanged; {lst_size} unchanged; 0<=i && i<=lst_size; sum==prefix(A,i);
        take B = each (integer k; 0<=k && k<lst_size) { RW<int>(array_shift<int>(lst,k)) }; B==A;
    @*/
    {
        /*@ unfold prefix(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ instantiate i+1; @*/
        /*@ focus RW<int>, i; @*/
        if (i % 3 == 0) sum += lst[i] * lst[i];
        else if (i % 4 == 0) sum += lst[i] * lst[i] * lst[i];
        else sum += lst[i];
    }
    return sum;
}
