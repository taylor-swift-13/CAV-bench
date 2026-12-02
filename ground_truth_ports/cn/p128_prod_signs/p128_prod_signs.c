/*@ function (integer) mag(integer x) { x<0 ? -x : x }
function (integer) sign(integer x) { x<0 ? -1 : (x==0 ? 0 : 1) }
function [rec] (integer) magnitude(map<integer,integer> a,integer k) {
    k<=0 ? 0 : magnitude(a,k-1)+mag(a[k-1])
}
function [rec] (integer) signs(map<integer,integer> a,integer k) {
    k<=0 ? 1 : signs(a,k-1)*sign(a[k-1])
} @*/
int abs(int x)
/*@ requires -2147483648<x; ensures return==mag(x); @*/
{
    if (x < 0) return -x;
    else return x;
}
int p128_prod_signs(int* arr, int arr_size)
/*@ requires 0<=arr_size && arr_size<2147483647;
    take A = each (integer k; 0<=k && k<arr_size) { RW<int>(array_shift<int>(arr,k)) };
    each (integer k; 0<=k && k<arr_size) { -2147483648<A[k] && A[k]<=2147483647 };
    each (integer k; 0<=k && k<=arr_size) { 0<=magnitude(A,k) && magnitude(A,k)<=2147483647 };
    ensures return==(arr_size==0 ? -32768 : magnitude(A,arr_size)*signs(A,arr_size));
    take B = each (integer k; 0<=k && k<arr_size) { RW<int>(array_shift<int>(arr,k)) }; each (integer k; 0<=k && k<arr_size) {B[k]==A[k]};
@*/
{
    if (arr_size == 0) return -32768;
    int i, sum = 0, prods = 1;
    /*@ unfold magnitude(A,0); @*/
    /*@ unfold signs(A,0); @*/
    for (i = 0; i < arr_size; i++)
    /*@ inv {arr} unchanged; {arr_size} unchanged; arr_size>0; 0<=i && i<=arr_size;
        take B = each (integer k; 0<=k && k<arr_size) { RW<int>(array_shift<int>(arr,k)) }; B==A;
        0<=sum && sum<=2147483647; -1<=prods && prods<=1;
        sum==magnitude(A,i); prods==signs(A,i);
    @*/
    {
        /*@ unfold magnitude(A,i+1); @*/
        /*@ unfold signs(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ instantiate i+1; @*/
        /*@ focus RW<int>, i; @*/
        int current = arr[i];
        int mag = abs(current);
        sum += mag;
        if (current == 0) prods = 0;
        if (current < 0) prods = -prods;
   }
   /*@ split_case prods==0; @*/
   /*@ split_case prods==1; @*/
   return sum * prods;
}
