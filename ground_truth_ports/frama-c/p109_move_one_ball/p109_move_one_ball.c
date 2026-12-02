/*@ logic integer desc{L}(int *a,integer n) =
    n<=1 ? 0 : desc(a,n-1)+(a[n-1]<a[n-2] ? 1 : 0); */
/*@ requires 1<=arr_size<2147483647;
    requires \valid(arr+(0..arr_size-1)) && \initialized(arr+(0..arr_size-1));
    requires \forall integer i,j; 0<=i<j<arr_size ==> arr[i]!=arr[j];
    assigns \nothing;
    ensures \result == ((desc(arr,arr_size)+(arr[arr_size-1]>arr[0] ? 1 : 0))<2 ? 1 : 0);
*/
int p109_move_one_ball(int *arr, int arr_size)
{
    int num = 0;
    int i;
    /*@ loop invariant 1<=i<=arr_size && 0<=num<i && num==desc(arr,i);
        loop assigns i,num; loop variant arr_size-i; */
    for (i = 1; i < arr_size; i++)
        if (arr[i] < arr[i - 1]) num += 1;
    if (arr[arr_size - 1] > arr[0]) num += 1;
    if (num < 2) return 1;
    return 0;
}
