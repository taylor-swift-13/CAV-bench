/*@ logic integer term{L}(int *a, integer n, integer j) = a[j] != a[n-1-j] ? 1 : 0;
    logic integer prefix{L}(int *a, integer n, integer j) =
        j <= 0 ? 0 : prefix(a,n,j-1) + term(a,n,j-1);
*/
/*@ requires 0 <= arr_size < 2147483647;
    requires \valid(arr+(0..arr_size-1));
    requires \initialized(arr+(0..arr_size-1));
    assigns \nothing;
    ensures \result == prefix(arr,arr_size,arr_size/2);
*/
int p073_smallest_change(int *arr, int arr_size)
{
    int out = 0;
    int i;
    /*@ loop invariant 0 <= i <= arr_size/2;
        loop invariant out == prefix(arr,arr_size,i);
        loop invariant 0 <= out <= i;
        loop assigns i,out;
        loop variant arr_size/2-i;
    */
    for (i = 0; i < arr_size - 1 - i; i++) {
        /*@ assert prefix(arr,arr_size,i+1) == prefix(arr,arr_size,i)+term(arr,arr_size,i); */
        if (arr[i] != arr[arr_size - 1 - i])
            out += 1;
    }
    return out;
}
