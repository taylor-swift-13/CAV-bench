/*@ requires 0 <= arr_size < 2147483647;
    requires \valid(arr+(0..arr_size-1)) && \initialized(arr+(0..arr_size-1));
    requires \forall integer j,k; 0 <= j < k < arr_size ==> arr[j] != arr[k];
    assigns \nothing;
    ensures -1 <= \result < arr_size;
    ensures \result >= 0 ==> arr[\result] <= \result;
    ensures \forall integer k; 0 <= k < arr_size && arr[k] <= k ==> k <= \result;
*/
int p135_can_arrange(int* arr, int arr_size)
{
    int max = -1;
    int i;
    /*@ loop invariant 0 <= i <= arr_size && -1 <= max < i;
        loop invariant max >= 0 ==> arr[max] <= max;
        loop invariant \forall integer k; 0 <= k < i && arr[k] <= k ==> k <= max;
        loop assigns i,max;
        loop variant arr_size-i;
    */
    for (i = 0; i < arr_size; i++)
        if (arr[i] <= i) max = i;
    return max;
}
