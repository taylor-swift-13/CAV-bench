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

/*@ function [rec] (integer) below(map<integer,integer> a,integer n,integer value) {
    n<=0 ? 0 : below(a,n-1,value)+(a[n-1]<value ? 1 : 0)
}


function (integer) natval(integer v) { v<0 ? 0 : v }
function [rec] (integer) nat_below(map<integer,integer> a,integer n,integer v) {
    n<=0 ? 0 : nat_below(a,n-1,v)+(natval(a[n-1])<v ? 1 : 0)
}
function (boolean) nat_ranked(map<integer,integer> a,integer n,integer j,integer v) {
    nat_below(a,n,natval(v))<=j && j<nat_below(a,n,natval(v)+1)
}
function [rec] (boolean) odd_digits(integer v) {
    v<=0 ? true : rem(v,2)!=0 && odd_digits(v/10)
}
function [rec] (integer) kept(map<integer,integer> a,integer n) {
    n<=0 ? 0 : kept(a,n-1)+(odd_digits(a[n-1]) ? 1 : 0)
}
function [rec] (map<integer,integer>) selected(map<integer,integer> a,integer n) {
    n<=0 ? a : (odd_digits(a[n-1]) ? selected(a,n-1)[kept(a,n-1): a[n-1]] : selected(a,n-1))
}
@*/
void sort_int_array(int *array, int init_size,int size,int ascending);
/*@ spec sort_int_array(pointer array,integer init_size,integer size,integer ascending);
    requires cn_ghost map<integer,integer> a; !is_null(array); 0<=init_size && init_size<=size && size<2147483647;
    take X=each(integer j; 0<=j && j<init_size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<init_size) { X[j]==a[j] };
    take T=each(integer j; init_size<=j && j<size) { W<int>(array_shift<int>(array,j)) };
    ensures take Y=each(integer j; 0<=j && j<size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<size) { -2147483648<=Y[j] && Y[j]<=2147483647 };
    each(integer j; 0<=j && j<init_size) { ascending==0 || nat_ranked(a,init_size,j,Y[j]) };
    each(integer v; true) { below(Y,init_size,v)==below(a,init_size,v) };
@*/
int has_only_odd_digits_int(int value)
/*@ requires 0<value && value<2147483647; ensures (return!=0)==odd_digits(value); @*/
{
    int num = value;
    int u = 1;
    if (num == 0) {
        u = 0;
    }
    /*@ unfold odd_digits(0); @*/
    while (num > 0 && u)
    /*@ inv {value} unchanged; 0<=num && num<=value; (u==0 || u==1); odd_digits(value)==(u!=0 && odd_digits(num)); @*/
    {
        /*@ unfold odd_digits(num); @*/
        if (num % 2 == 0) {
            u = 0;
        }
        num = num / 10;
    }
    /*@ unfold odd_digits(num); @*/
    return u;
}
IntArray *p104_unique_digits(int *x, int x_size)
/*@ requires 0<=x_size && x_size<2147483647;
    take A=each(integer j; 0<=j && j<x_size) { RW<int>(array_shift<int>(x,j)) }; each(integer j; 0<=j && j<x_size) { 0<A[j] && A[j]<2147483647 };
    let picked=selected(A,x_size); let count=kept(A,x_size);
    ensures !is_null(return);
    take D=RW<int *>(member_shift<IntArray>(return,data)); !is_null(D); take N=RW<int>(member_shift<IntArray>(return,size)); N==count && 0<=N && N<=x_size;
    take O=each(integer j; 0<=j && j<x_size) { RW<int>(array_shift<int>(D,j)) }; each(integer j; 0<=j && j<N) { nat_ranked(picked,N,j,O[j]) };
    take B=each(integer j; 0<=j && j<x_size) { RW<int>(array_shift<int>(x,j)) }; each(integer j; 0<=j && j<x_size) { B[j]==A[j] };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = 0;
    out->data = malloc_int_array(x_size);
    int *data = out->data;
    int output_size = 0;
    int i;
    /*@ unfold kept(A,0); @*/
    for (i = 0; i < x_size; i++)
    /*@ inv {x} unchanged; {x_size} unchanged; 0<=i && i<=x_size; 0<=output_size && output_size<=i; output_size==kept(A,i);
        !is_null(out); !is_null(data); take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take N=RW<int>(member_shift<IntArray>(out,size)); N==0;
        take B=each(integer j; 0<=j && j<x_size) { RW<int>(array_shift<int>(x,j)) }; B==A;
        take P=each(integer j; 0<=j && j<output_size) { RW<int>(array_shift<int>(data,j)) }; each(integer j; 0<=j && j<output_size) { P[j]==selected(A,i)[j] };
        take U=each(integer j; output_size<=j && j<x_size) { W<int>(array_shift<int>(data,j)) };
    @*/
    {
        /*@ unfold selected(A,i+1); @*/
        /*@ unfold kept(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        int current = x[i];
        int u = has_only_odd_digits_int(current);
        if (u) {
            /*@ focus W<int>, output_size; @*/
            data[output_size] = current;
            /*@ focus RW<int>, output_size; @*/
            output_size = output_size + 1;
        }
    }
    sort_int_array(data, output_size, x_size, 1 /*@ picked @*/);
    out->size = output_size;
    return out;
}
