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

void free_int_array(int *array, int size);
/*@ spec free_int_array(pointer array,integer size);
    requires !is_null(array); 0<=size && size<2147483647; take A=each(integer j; 0<=j && j<size) { RW<int>(array_shift<int>(array,j)) };
    ensures true;
@*/
/*@ function [rec] (integer) bits(integer v) {
    v<=0 ? 0 : rem(v,2)+bits(v/2)
}
function (boolean) exchange(integer left,integer right) {
    bits(right)<bits(left) || (bits(right)==bits(left) && right<left)
}
function (map<integer,integer>) swap_at(map<integer,integer> a,integer j) {
    exchange(a[j-1],a[j]) ? a[(j-1): a[j], j: a[j-1]] : a
}
function [rec] (map<integer,integer>) pass_prefix(map<integer,integer> a,integer steps) {
    steps<=0 ? a : swap_at(pass_prefix(a,steps-1),steps)
}
function [rec] (map<integer,integer>) passes(map<integer,integer> a,integer size,integer k) {
    k<=0 ? a : pass_prefix(passes(a,size,k-1),size-1)
}
@*/
int abs(int x)
/*@ requires -2147483648<x && x<=2147483647; ensures return==(x<0 ? -x : x); @*/
{
    if (x < 0) return -x;
    else return x;
}
IntArray *p116_sort_array(int* arr, int arr_size)
/*@ requires 0<=arr_size && arr_size<2147483647;
    take A=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(arr,z)) };
    each(integer z; 0<=z && z<arr_size) { 0<=A[z] && A[z]<2147483647 };
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take R=RW<int>(member_shift<IntArray>(return,size)); R==arr_size;
    let ordered=passes(A,arr_size,arr_size); take Y=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(D,z)) }; each(integer z; 0<=z && z<arr_size) { Y[z]==ordered[z] };
    take B=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(arr,z)) }; each(integer z; 0<=z && z<arr_size) { B[z]==A[z] };
@*/
{
    IntArray *out = malloc_int_array_struct();
    int* bin = 0;
    int m = 0;
    out->size = arr_size;
    out->data = malloc_int_array(arr_size);
    int *data = out->data;
    if (data == 0) {
        out->size = 0;
        return out;
    }
    int i;
    for (i = 0; i < arr_size; i++)
    /*@ inv {arr} unchanged; {arr_size} unchanged; !is_null(out) && !is_null(data);
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take R=RW<int>(member_shift<IntArray>(out,size)); R==arr_size;
        take B=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(arr,z)) }; each(integer z; 0<=z && z<arr_size) { B[z]==A[z] };
        0<=i && i<=arr_size;
        take V=each(integer z; 0<=z && z<i) { RW<int>(array_shift<int>(data,z)) }; each(integer z; 0<=z && z<i) { V[z]==A[z] };
        take U=each(integer z; i<=z && z<arr_size) { W<int>(array_shift<int>(data,z)) };
    @*/
    {
        /*@ focus W<int>, i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        data[i] = arr[i];
        /*@ focus RW<int>, i; @*/
    }
    bin = malloc_int_array(arr_size);
    if (bin == 0) {
        free_int_array(data, arr_size);
        out->data = 0;
        out->size = 0;
        return out;
    }
    for (i=0;i<arr_size;i++)
    /*@ inv {arr} unchanged; {arr_size} unchanged; !is_null(out) && !is_null(data);
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take R=RW<int>(member_shift<IntArray>(out,size)); R==arr_size;
        take B=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(arr,z)) }; each(integer z; 0<=z && z<arr_size) { B[z]==A[z] };
        !is_null(bin); 0<=i && i<=arr_size;
        take V=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(data,z)) }; each(integer z; 0<=z && z<arr_size) { V[z]==A[z] };
        take K=each(integer z; 0<=z && z<i) { RW<int>(array_shift<int>(bin,z)) }; each(integer z; 0<=z && z<i) { K[z]==bits(A[z]) };
        take T=each(integer z; i<=z && z<arr_size) { W<int>(array_shift<int>(bin,z)) };
    @*/
    {
        int b = 0;
        int n = 0;
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        n = out->data[i];
        n = abs(n);
        b = 0;
        while (n>0)
        /*@ inv {arr} unchanged; {arr_size} unchanged; !is_null(out) && !is_null(data);
            take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take R=RW<int>(member_shift<IntArray>(out,size)); R==arr_size;
            take B=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(arr,z)) }; each(integer z; 0<=z && z<arr_size) { B[z]==A[z] };
            !is_null(bin); 0<=i && i<arr_size; 0<=b && 0<=n && b+n<=A[i]; b+bits(n)==bits(A[i]);
            take V=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(data,z)) }; each(integer z; 0<=z && z<arr_size) { V[z]==A[z] };
            take K=each(integer z; 0<=z && z<i) { RW<int>(array_shift<int>(bin,z)) }; each(integer z; 0<=z && z<i) { K[z]==bits(A[z]) };
            take T=each(integer z; i<=z && z<arr_size) { W<int>(array_shift<int>(bin,z)) };
        @*/
        {
            /*@ instantiate i; @*/
            /*@ unfold bits(n); @*/
            b+=n%2;n=n/2;
        }
        /*@ unfold bits(0); @*/
        /*@ focus W<int>, i; @*/
        bin[i] = b;
        /*@ focus RW<int>, i; @*/
    }
    /*@ unfold passes(A,arr_size,0); @*/
    for (i=0;i<arr_size;i++)
    /*@ inv {arr} unchanged; {arr_size} unchanged; !is_null(out) && !is_null(data);
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take R=RW<int>(member_shift<IntArray>(out,size)); R==arr_size;
        take B=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(arr,z)) }; each(integer z; 0<=z && z<arr_size) { B[z]==A[z] };
        !is_null(bin); 0<=i && i<=arr_size;
        let state=passes(A,arr_size,i);
        take V=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(data,z)) }; each(integer z; 0<=z && z<arr_size) { V[z]==state[z] };
        take K=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(bin,z)) }; each(integer z; 0<=z && z<arr_size) { K[z]==bits(state[z]) };
    @*/
    {
        int j;
        /*@ unfold pass_prefix(passes(A,arr_size,i),0); @*/
        for (j=1;j<arr_size;j++)
        /*@ inv {arr} unchanged; {arr_size} unchanged; !is_null(out) && !is_null(data);
            take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take R=RW<int>(member_shift<IntArray>(out,size)); R==arr_size;
            take B=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(arr,z)) }; each(integer z; 0<=z && z<arr_size) { B[z]==A[z] };
            !is_null(bin); 0<=i && i<arr_size; 1<=j && j<=arr_size;
            let state=pass_prefix(passes(A,arr_size,i),j-1);
            take V=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(data,z)) }; each(integer z; 0<=z && z<arr_size) { V[z]==state[z] };
            take K=each(integer z; 0<=z && z<arr_size) { RW<int>(array_shift<int>(bin,z)) }; each(integer z; 0<=z && z<arr_size) { K[z]==bits(state[z]) };
        @*/
        {
            /*@ instantiate j; @*/
            /*@ instantiate j-1; @*/
            /*@ focus RW<int>, j; @*/
            /*@ focus RW<int>, j-1; @*/
            /*@ unfold pass_prefix(passes(A,arr_size,i),j); @*/
            if (bin[j]<bin[j-1] || (bin[j]==bin[j-1] && data[j]<data[j-1]))
            {
                m=out->data[j];out->data[j]=out->data[j-1];out->data[j-1]=m;
                m=bin[j];bin[j]=bin[j-1];bin[j-1]=m;
                /*@ focus RW<int>, j; @*/
                /*@ focus RW<int>, j-1; @*/
            }
        }
        /*@ unfold passes(A,arr_size,i+1); @*/
    }
    free_int_array(bin, arr_size);
    return out;
}
