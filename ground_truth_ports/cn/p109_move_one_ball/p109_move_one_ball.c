/*@ function [rec] (integer) desc(map<integer,integer> a,integer n) {
    n<=1 ? 0 : desc(a,n-1)+(a[n-1]<a[n-2] ? 1 : 0)
} @*/
/*@ function [rec] (boolean) absent(map<integer,integer> a,integer n,integer x) {
    n<=0 ? true : a[n-1]!=x && absent(a,n-1,x)
} @*/
/*@ function [rec] (boolean) distinct_prefix(map<integer,integer> a,integer n) {
    n<=1 ? true : distinct_prefix(a,n-1) && absent(a,n-1,a[n-1])
} @*/
int p109_move_one_ball(int *arr, int arr_size)
/*@ requires 1<=arr_size && arr_size<2147483647;
    take A = each (integer k; 0<=k && k<arr_size) { RW<int>(array_shift<int>(arr,k)) };
    distinct_prefix(A,arr_size);
    ensures return==((desc(A,arr_size)+(A[arr_size-1]>A[0] ? 1 : 0))<2 ? 1 : 0);
    take R = each (integer k; 0<=k && k<arr_size) { RW<int>(array_shift<int>(arr,k)) }; each (integer k; 0<=k && k<arr_size) { R[k]==A[k] };
@*/
{
    int num = 0;
    int i;
    /*@ unfold desc(A,1); @*/
    for (i = 1; i < arr_size; i++)
    /*@ inv {arr} unchanged; {arr_size} unchanged;
        1<=i && i<=arr_size && 0<=num && num<i && num==desc(A,i);
        take R = each (integer k; 0<=k && k<arr_size) { RW<int>(array_shift<int>(arr,k)) }; each (integer k; 0<=k && k<arr_size) { R[k]==A[k] };
    @*/
    {
        /*@ unfold desc(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate (i-1); @*/
        /*@ focus RW<int>, (i-1); @*/
        if (arr[i] < arr[i - 1]) num += 1;
    }
    /*@ split_case (arr_size==1); @*/
    /*@ instantiate 0; @*/
    /*@ instantiate (arr_size-1); @*/
    /*@ focus RW<int>, 0; @*/
    /*@ focus RW<int>, (arr_size-1); @*/
    if (arr[arr_size - 1] > arr[0]) num += 1;
    if (num < 2) return 1;
    return 0;
}
