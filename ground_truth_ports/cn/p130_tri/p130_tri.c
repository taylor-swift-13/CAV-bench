typedef struct {
    int* data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct();
/*@ spec malloc_int_array_struct();
    requires true;
    ensures !is_null(return);
        take D = W<int *>(member_shift<IntArray>(return,data));
        take N = W<int>(member_shift<IntArray>(return,size));
@*/

int *malloc_int_array(int size);
/*@ spec malloc_int_array(integer size);
    requires 0 <= size && size < 2147483647;
    ensures !is_null(return); take U = each (integer k; 0 <= k && k < size) { W<int>(array_shift<int>(return, k)) };
@*/

/*@ function [rec] (integer) tri(integer k) {
    k<=0 ? 1 : (k==1 ? 3 : (rem(k,2)==0 ? 1+k/2 : (1+(k-1)/2)+tri(k-2)+(1+(k+1)/2)))
} @*/
IntArray *p130_tri(int n)
/*@ requires 0<=n && n+1<2147483647;
    each (integer k; 0<=k && k<=n) { -2147483648<=tri(k) && tri(k)<=2147483647 };
    each (integer k; 2<=k && k<=n) { -2147483648<=1+k/2 && 1+k/2<=2147483647 &&
        -2147483648<=tri(k-1)+tri(k-2)+1+(k+1)/2 && tri(k-1)+tri(k-2)+1+(k+1)/2<=2147483647 };
    ensures !is_null(return);
    take D = RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take N = RW<int>(member_shift<IntArray>(return,size)); N==n+1;
    take O = each (integer j; 0<=j && j<n+1) { RW<int>(array_shift<int>(D,j)) };
    each (integer j; 0<=j && j<n+1) { O[j]==tri(j) };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = n + 1;
    out->data = malloc_int_array(n + 1);
    int *data = out->data;
    /*@ unfold tri(0); @*/
    /*@ focus W<int>, 0; @*/
    data[0] = 1;
    /*@ focus RW<int>, 0; @*/
    if (n == 0) return out;
    /*@ unfold tri(1); @*/
    /*@ focus W<int>, 1; @*/
    data[1] = 3;
    int i;
    /*@ focus RW<int>, 1; @*/
    for (i = 2; i <= n; i++)
    /*@ inv {n} unchanged; !is_null(out); !is_null(data); n>=1; 2<=i && i<=n+1;
        take D = RW<int *>(member_shift<IntArray>(out,data)); D==data;
        take N = RW<int>(member_shift<IntArray>(out,size)); N==n+1;
        take P = each (integer j; 0<=j && j<i) { RW<int>(array_shift<int>(data,j)) };
        take U = each (integer j; i<=j && j<n+1) { W<int>(array_shift<int>(data,j)) };
        each (integer j; 0<=j && j<i) { P[j]==tri(j) };
    @*/
    {
        /*@ unfold tri(i); @*/
        /*@ unfold tri(i-1); @*/
        /*@ instantiate i; @*/
        /*@ instantiate i-1; @*/
        /*@ instantiate i-2; @*/
        /*@ focus RW<int>, i-1; @*/
        /*@ focus RW<int>, i-2; @*/
        /*@ focus W<int>, i; @*/
        if (i % 2 == 0) data[i] = 1 + i / 2;
        else data[i] = data[i - 1] + data[i - 2] + 1 + (i + 1) / 2;
        /*@ focus RW<int>, i; @*/
    }
    return out;
}
