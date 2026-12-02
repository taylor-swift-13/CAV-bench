/*@ function (integer) term(map<integer,integer> a, integer n, integer j) { (-99 <= a[j] && a[j] <= 99) ? a[j] : 0 }
function [rec] (integer) remaining_sum(map<integer,integer> a, integer n, integer j, integer limit) {
    j >= limit ? 0 : term(a,n,j) + remaining_sum(a,n,j+1,limit)
}
function [rec] (boolean) safe_steps(map<integer,integer> a, integer n, integer j, integer limit, integer v) {
    j >= limit ? true : -2147483648 <= v && v <= 2147483647 &&
        -2147483648 <= v+a[j] && v+a[j] <= 2147483647 &&
        safe_steps(a,n,j+1,limit,v+term(a,n,j))
}
@*/
int p122_add_elements(int *arr, int arr_size, int k)
/*@ requires 1 <= arr_size && arr_size < 2147483647;
    1 <= k && k <= arr_size;
    take A = each (integer j; 0 <= j && j < arr_size) { RW<int>(array_shift<int>(arr,j)) };
    each (integer j; 0 <= j && j < arr_size) { -2147483648 <= A[j] && A[j] <= 2147483647 };
    safe_steps(A,arr_size,0,k,0);
    ensures take B = each (integer j; 0 <= j && j < arr_size) { RW<int>(array_shift<int>(arr,j)) };
    each (integer j; 0 <= j && j < arr_size) { B[j] == A[j] };
    return == remaining_sum(A,arr_size,0,k);
@*/
{
    int s = 0;
    int i;
    for (i = 0; i < k; i++)
    /*@ inv {arr} unchanged; {arr_size} unchanged; {k} unchanged; 0 <= i && i <= k;
        take B = each (integer j; 0 <= j && j < arr_size) { RW<int>(array_shift<int>(arr,j)) }; B == A;
        s + remaining_sum(A,arr_size,i,k) == remaining_sum(A,arr_size,0,k);
        safe_steps(A,arr_size,i,k,s);
    @*/
    {
        /*@ unfold remaining_sum(A,arr_size,i,k); @*/
        /*@ unfold safe_steps(A,arr_size,i,k,s); @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        if (arr[i] >= -99 && arr[i] <= 99)
            s += arr[i];
    }
    /*@ unfold remaining_sum(A,arr_size,i,k); @*/
    return s;
}
