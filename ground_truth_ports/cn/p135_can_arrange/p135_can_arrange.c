/*@ function [rec] (boolean) absent(map<integer,integer> a, integer n, integer v) {
        n <= 0 ? true : a[n-1] != v && absent(a,n-1,v)
    }
    function [rec] (boolean) distinct_prefix(map<integer,integer> a, integer n) {
        n <= 0 ? true : absent(a,n-1,a[n-1]) && distinct_prefix(a,n-1)
    } @*/
int p135_can_arrange(int* arr, int arr_size)
/*@ requires 0 <= arr_size && arr_size < 2147483647;
        take A = each (integer k; 0 <= k && k < arr_size) { RW<int>(array_shift<int>(arr,k)) };
        distinct_prefix(A,arr_size);
    ensures take B = each (integer k; 0 <= k && k < arr_size) { RW<int>(array_shift<int>(arr,k)) };
        B == A; -1 <= return && return < arr_size;
        return < 0 || A[return] <= return;
        each (integer k; 0 <= k && k < arr_size) { A[k] > k || k <= return };
@*/
{
    int max = -1;
    int i;
    for (i = 0; i < arr_size; i++)
    /*@ inv take B = each (integer k; 0 <= k && k < arr_size) { RW<int>(array_shift<int>(arr,k)) };
        B == A; {arr} unchanged; {arr_size} unchanged;
        0 <= i && i <= arr_size; -1 <= max && max < i;
        max < 0 || A[max] <= max;
        each (integer k; 0 <= k && k < i) { A[k] > k || k <= max };
    @*/
    {
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        if (arr[i] <= i) max = i;
    }
    return max;
}
