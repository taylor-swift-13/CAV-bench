/*@ logic integer term{L}(int *a, integer n, integer j) = (-99 <= a[j] && a[j] <= 99) ? a[j] : 0;
    logic integer prefix{L}(int *a, integer n, integer j) =
        j <= 0 ? 0 : prefix(a,n,j-1) + term(a,n,j-1);
*/
/*@ requires 1 <= arr_size < 2147483647;
    requires \valid(arr+(0..arr_size-1));
    requires \initialized(arr+(0..arr_size-1));
    requires 1 <= k <= arr_size;
    requires \forall integer j; 0 <= j < k ==>
        -2147483648 <= prefix(arr,arr_size,j) <= 2147483647 &&
        -2147483648 <= prefix(arr,arr_size,j)+arr[j] <= 2147483647;
    assigns \nothing;
    ensures \result == prefix(arr,arr_size,k);
*/
int p122_add_elements(int *arr, int arr_size, int k)
{
    int s = 0;
    int i;
    /*@ loop invariant 0 <= i <= k;
        loop invariant s == prefix(arr,arr_size,i);
        loop assigns i,s;
        loop variant k-i;
    */
    for (i = 0; i < k; i++) {
        /*@ assert prefix(arr,arr_size,i+1) == prefix(arr,arr_size,i)+term(arr,arr_size,i); */
        if (arr[i] >= -99 && arr[i] <= 99)
            s += arr[i];
    }
    return s;
}
