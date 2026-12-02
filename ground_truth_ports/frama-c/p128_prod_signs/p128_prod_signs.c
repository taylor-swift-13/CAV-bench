/*@ logic integer abs_value(integer x) = x<0 ? -x : x;
    logic integer value_sign(integer x) = x<0 ? -1 : (x==0 ? 0 : 1);
    logic integer magnitude{L}(int *a,integer k) =
        k<=0 ? 0 : magnitude(a,k-1)+abs_value(a[k-1]);
    logic integer signs{L}(int *a,integer k) =
        k<=0 ? 1 : signs(a,k-1)*value_sign(a[k-1]);
*/
/*@ requires -2147483648<x; assigns \nothing; ensures \result==abs_value(x); */
int abs(int x)
{
    if (x < 0) return -x;
    else return x;
}
/*@ requires 0<=arr_size<2147483647 && \valid(arr+(0..arr_size-1)) && \initialized(arr+(0..arr_size-1));
    requires \forall integer k; 0<=k<arr_size ==> -2147483648<arr[k];
    requires \forall integer k; 0<=k<=arr_size ==> 0<=magnitude(arr,k)<=2147483647;
    assigns \nothing;
    ensures \result==(arr_size==0 ? -32768 : magnitude(arr,arr_size)*signs(arr,arr_size));
*/
int p128_prod_signs(int* arr, int arr_size)
{
    if (arr_size == 0) return -32768;
    int i, sum = 0, prods = 1;
    /*@ loop invariant 0<=i<=arr_size && 0<=sum<=2147483647 && -1<=prods<=1;
        loop invariant sum==magnitude(arr,i) && prods==signs(arr,i);
        loop assigns i,sum,prods; loop variant arr_size-i; */
    for (i = 0; i < arr_size; i++)
    {
        /*@ assert magnitude(arr,i+1)==magnitude(arr,i)+abs_value(arr[i]); */
        /*@ assert signs(arr,i+1)==signs(arr,i)*value_sign(arr[i]); */
        int current = arr[i];
        int mag = abs(current);
        sum += mag;
        if (current == 0) prods = 0;
        if (current < 0) prods = -prods;
   }
   return sum * prods;
}
