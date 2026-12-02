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
function (boolean) ranked(map<integer,integer> a,integer n,integer pos,integer value) {
    below(a,n,value)<=pos && pos<below(a,n,value+1)
}
 @*/
/*@ function (integer) next_value(integer v) { rem(v,2)==0 ? v/2 : 3*v+1 }
function [rec] (integer) written(map<integer,integer> trace,integer steps) {
    steps<=0 ? 1 : written(trace,steps-1)+(rem(trace[steps-1],2)==1 ? 1 : 0)
}
function [rec] (map<integer,integer>) odd_prefix(map<integer,integer> trace,integer steps) {
    steps<=0 ? trace[0: 1] : (rem(trace[steps-1],2)==1 ?
        odd_prefix(trace,steps-1)[written(trace,steps-1): trace[steps-1]] : odd_prefix(trace,steps-1))
} @*/
void sort_int_array(int *array, int init_size,int size,int ascending);
/*@ spec sort_int_array(pointer array,integer init_size,integer size,integer ascending);
    requires cn_ghost map<integer,integer> a; !is_null(array); 0<=init_size && init_size<=size && size<2147483647;
    take X=each(integer j; 0<=j && j<init_size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<init_size) { X[j]==a[j] };
    take T=each(integer j; init_size<=j && j<size) { W<int>(array_shift<int>(array,j)) };
    ensures take Y=each(integer j; 0<=j && j<size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<size) { -2147483648<=Y[j] && Y[j]<=2147483647 };
    each(integer j; 0<=j && j<init_size) { ascending==0 || ranked(a,init_size,j,Y[j]) };
    each(integer v; true) { below(Y,init_size,v)==below(a,init_size,v) };
@*/
IntArray *p123_get_odd_collatz(int n)
/*@ requires cn_ghost map<integer,integer> trace,map<integer,integer> position,integer last;
    0<=last; trace[0]==n; trace[last]==1;
    each(integer j; 0<=j && j<=last) { position[trace[j]]==j && 0<trace[j] && 3*trace[j]+1<2147483647 };
    each(integer j; 0<=j && j<last) { trace[j]!=1 && trace[j+1]==next_value(trace[j]) && written(trace,j)<1024 };
    let count=written(trace,last); let values=odd_prefix(trace,last);
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take N=RW<int>(member_shift<IntArray>(return,size)); N==count && 0<N && N<=1024;
    take O=each(integer j; 0<=j && j<1024) { RW<int>(array_shift<int>(D,j)) };
    each(integer j; 0<=j && j<N) { ranked(values,N,j,O[j]) };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = 0;
    out->data = malloc_int_array(1024);
    int *data = out->data;
    int output_size = 0;
    /*@ focus W<int>, 0; @*/
    data[output_size] = 1;
    /*@ focus RW<int>, 0; @*/
    /*@ instantiate 0; @*/
    /*@ unfold odd_prefix(trace,0); @*/
    /*@ unfold written(trace,0); @*/
    output_size = output_size + 1;
    while (n != 1)
    /*@ inv let step=position[n]; 0<=step && step<=last && trace[step]==n;
        !is_null(out); !is_null(data); output_size==written(trace,step); 0<output_size && output_size<=1024;
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take N=RW<int>(member_shift<IntArray>(out,size)); N==0;
        take P=each(integer j; 0<=j && j<output_size) { RW<int>(array_shift<int>(data,j)) };
        each(integer j; 0<=j && j<output_size) { P[j]==odd_prefix(trace,step)[j] };
        take U=each(integer j; output_size<=j && j<1024) { W<int>(array_shift<int>(data,j)) };
    @*/
    {
        /*@ instantiate step; @*/
        /*@ instantiate (step+1); @*/
        /*@ unfold written(trace,step+1); @*/
        /*@ unfold odd_prefix(trace,step+1); @*/
        if (n % 2 == 1) {
            /*@ focus W<int>, output_size; @*/
            data[output_size] = n;
            /*@ focus RW<int>, output_size; @*/
            output_size++;
            n = n * 3 + 1;
        } else {
            n = n / 2;
        }
    }
    /*@ instantiate last; @*/
    sort_int_array(data, output_size, 1024, 1 /*@ values @*/);
    out->size = output_size;
    return out;
}
