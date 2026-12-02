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
/*@ function [rec] (boolean) member_from(map<integer,integer> a,integer n,integer x,integer k) {
    k>=n ? false : a[k]==x || member_from(a,n,x,k+1)
} @*/
/*@ function [rec] ({integer size,map<integer,integer> items}) distinct_prefix(map<integer,integer> a,integer k) {
    k<=0 ? {size:0,items:a} : (let prior=distinct_prefix(a,k-1);
    !member_from(prior.items,prior.size,a[k-1],0) ?
    {size:prior.size+1,items:prior.items[prior.size: a[k-1]]} : prior)
} @*/
int contains(int *a, int n, int x)
/*@ requires cn_ghost map<integer,integer> model; 0<=n && n<2147483647;
    take X=each(integer u; 0<=u && u<n) { RW<int>(array_shift<int>(a,u)) }; each(integer u; 0<=u && u<n) { X[u]==model[u] }; each(integer u; 0<=u && u<n) { -2147483648<=model[u] && model[u]<=2147483647 };
    let found=member_from(model,n,x,0);
    ensures (return!=0)==found; take Y=each(integer u; 0<=u && u<n) { RW<int>(array_shift<int>(a,u)) }; each(integer u; 0<=u && u<n) { Y[u]==model[u] };
@*/
{
    int i;
    for (i = 0; i < n; i++)
    /*@ inv {a} unchanged; {n} unchanged; {x} unchanged; 0<=i && i<=n; found==member_from(model,n,x,i);
        take B=each(integer u; 0<=u && u<n) { RW<int>(array_shift<int>(a,u)) }; each(integer u; 0<=u && u<n) { B[u]==model[u] };
    @*/
    {
        /*@ unfold member_from(model,n,x,i); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        if (a[i] == x) {
            return 1;
        }
    }
    /*@ unfold member_from(model,n,x,n); @*/
    return 0;
}
void sort_int_array(int *array, int init_size,int size,int ascending);
/*@ spec sort_int_array(pointer array,integer init_size,integer size,integer ascending);
    requires cn_ghost map<integer,integer> a; !is_null(array); 0<=init_size && init_size<=size && size<2147483647;
    take X=each(integer j; 0<=j && j<init_size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<init_size) { X[j]==a[j] };
    take T=each(integer j; init_size<=j && j<size) { W<int>(array_shift<int>(array,j)) };
    ensures take Y=each(integer j; 0<=j && j<size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<size) { -2147483648<=Y[j] && Y[j]<=2147483647 };
    each(integer j; 0<=j && j<init_size) { ascending==0 || ranked(a,init_size,j,Y[j]) };
    each(integer v; true) { below(Y,init_size,v)==below(a,init_size,v) };
@*/
IntArray *p034_unique(int *l, int l_size)
/*@ requires 0<=l_size && l_size<2147483647;
    take A=each(integer u; 0<=u && u<l_size) { RW<int>(array_shift<int>(l,u)) }; each(integer u; 0<=u && u<l_size) { -2147483648<=A[u] && A[u]<=2147483647 };
    let final=distinct_prefix(A,l_size); let chosen=final.items;
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data)); !is_null(D); take N=RW<int>(member_shift<IntArray>(return,size)); N==final.size && 0<=N && N<=l_size;
    take O=each(integer u; 0<=u && u<l_size) { RW<int>(array_shift<int>(D,u)) }; each(integer u; 0<=u && u<N) { ranked(chosen,N,u,O[u]) };
    take RB=each(integer u; 0<=u && u<l_size) { RW<int>(array_shift<int>(l,u)) }; each(integer u; 0<=u && u<l_size) { RB[u]==A[u] };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = 0;
    out->data = malloc_int_array(l_size);
    int *data = out->data;
    int output_size = 0;
    int i;
    /*@ unfold distinct_prefix(A,0); @*/
    for (i = 0; i < l_size; i++)
    /*@ inv {l} unchanged; {l_size} unchanged; 0<=i && i<=l_size; let prev=distinct_prefix(A,i); let seen=prev.items; 0<=output_size && output_size<=i && output_size==prev.size;
        !is_null(out); !is_null(data); take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take N=RW<int>(member_shift<IntArray>(out,size)); N==0;
        take IB=each(integer u; 0<=u && u<l_size) { RW<int>(array_shift<int>(l,u)) }; each(integer u; 0<=u && u<l_size) { IB[u]==A[u] };
        take P=each(integer u; 0<=u && u<output_size) { RW<int>(array_shift<int>(data,u)) }; each(integer u; 0<=u && u<output_size) { P[u]==seen[u] }; each(integer u; 0<=u && u<output_size) { -2147483648<=seen[u] && seen[u]<=2147483647 };
        take U=each(integer u; output_size<=u && u<l_size) { W<int>(array_shift<int>(data,u)) };
    @*/
    {
        /*@ unfold distinct_prefix(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        int current = l[i];
        int in_output = contains(data, output_size, current /*@ seen @*/);
        if (!in_output) {
            /*@ focus W<int>, output_size; @*/
            data[output_size] = current;
            /*@ focus RW<int>, output_size; @*/
            output_size = output_size + 1;
        }
    }
    sort_int_array(data, output_size, l_size, 1 /*@ chosen @*/);
    out->size = output_size;
    return out;
}
