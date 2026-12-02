/*@ function (integer) term(map<integer,integer> a, integer n, integer j) { a[j] != a[n-1-j] ? 1 : 0 }
function [rec] (integer) remaining_sum(map<integer,integer> a, integer n, integer j, integer limit) {
    j >= limit ? 0 : term(a,n,j) + remaining_sum(a,n,j+1,limit)
}
@*/
int p073_smallest_change(int *arr, int arr_size)
/*@ requires 0 <= arr_size && arr_size < 2147483647;
    take A = each (integer j; 0 <= j && j < arr_size) { RW<int>(array_shift<int>(arr,j)) };
    each (integer j; 0 <= j && j < arr_size) { -2147483648 <= A[j] && A[j] <= 2147483647 };
    ensures take B = each (integer j; 0 <= j && j < arr_size) { RW<int>(array_shift<int>(arr,j)) };
    each (integer j; 0 <= j && j < arr_size) { B[j] == A[j] };
    return == remaining_sum(A,arr_size,0,arr_size/2);
@*/
{
    int out = 0;
    int i;
    for (i = 0; i < arr_size - 1 - i; i++)
    /*@ inv {arr} unchanged; {arr_size} unchanged; 0 <= i && i <= arr_size/2;
        take B = each (integer j; 0 <= j && j < arr_size) { RW<int>(array_shift<int>(arr,j)) }; B == A;
        out + remaining_sum(A,arr_size,i,arr_size/2) == remaining_sum(A,arr_size,0,arr_size/2);
        0 <= out && out <= i;
    @*/
    {
        /*@ unfold remaining_sum(A,arr_size,i,arr_size/2); @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, arr_size-1-i; @*/
        /*@ instantiate arr_size-1-i; @*/
        if (arr[i] != arr[arr_size - 1 - i])
            out += 1;
    }
    /*@ unfold remaining_sum(A,arr_size,i,arr_size/2); @*/
    return out;
}
