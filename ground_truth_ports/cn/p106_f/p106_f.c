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

/*@ function [rec] (integer) triangle(integer k) {
    k<=0 ? 0 : triangle(k-1)+k
}
function [rec] (integer) factorial(integer k) {
    k<=0 ? 1 : factorial(k-1)*k
}
function (integer) value(integer k) { rem(k,2)==0 ? factorial(k) : triangle(k) } @*/
IntArray *p106_f(int n)
/*@ requires 1<=n && n<2147483647;
    each (integer k; 1<=k && k<=n) { -2147483648<=triangle(k) && triangle(k)<=2147483647 && -2147483648<=factorial(k) && factorial(k)<=2147483647 };
    ensures !is_null(return);
    take D = RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take N = RW<int>(member_shift<IntArray>(return,size)); N==n;
    take O = each (integer j; 0<=j && j<n) { RW<int>(array_shift<int>(D,j)) };
    each (integer j; 0<=j && j<n) { O[j]==value(j+1) };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = n;
    out->data = malloc_int_array(n);
    int *data = out->data;
    int s = 0;
    int p = 1;
    int i;
    /*@ unfold triangle(0); @*/
    /*@ unfold factorial(0); @*/
    for (i = 0; i < n; i++)
    /*@ inv {n} unchanged; !is_null(out); !is_null(data); 0<=i && i<=n; s==triangle(i); p==factorial(i);
        take D = RW<int *>(member_shift<IntArray>(out,data)); D==data;
        take N = RW<int>(member_shift<IntArray>(out,size)); N==n;
        take P = each (integer j; 0<=j && j<i) { RW<int>(array_shift<int>(data,j)) };
        take U = each (integer j; i<=j && j<n) { W<int>(array_shift<int>(data,j)) };
        each (integer j; 0<=j && j<i) { P[j]==value(j+1) };
    @*/
    {
        /*@ unfold triangle(i+1); @*/
        /*@ unfold factorial(i+1); @*/
        /*@ split_case i==0; @*/
        /*@ instantiate i+1; @*/
        /*@ focus W<int>, i; @*/
        s += (i + 1);
        p *= (i + 1);
        if ((i + 1) % 2 == 0) data[i] = p;
        else data[i] = s;
        /*@ focus RW<int>, i; @*/
    }
    return out;
}
