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
void sort_int_array(int *array,int size);
/*@ spec sort_int_array(pointer array,integer size);
    requires cn_ghost map<integer,integer> contents,map<integer,integer> input;
    !is_null(array); 0<=size && size<2147483647;
    take X=each(integer z; 0<=z && z<size) { RW<int>(array_shift<int>(array,z)) };
    each(integer z; 0<=z && z<size) { X[z]==contents[z] && 0<=input[z] && input[z]<=2147483647 };
    size==0 || input[0]+input[size-1]<=2147483647;
    ensures take Sorted=each(integer z; 0<=z && z<size) { RW<int>(array_shift<int>(array,z)) };
    each(integer z; 0<=z && z<size) { -2147483648<=Sorted[z] && Sorted[z]<=2147483647 && ranked(contents,size,z,Sorted[z]) };
    each(integer z; 0<=z && z<size) { ranked(input,size,z,Sorted[z]) };
@*/
IntArray *p088_sort_array(int *array, int array_size)
/*@ requires 0<=array_size && array_size<2147483647;
    take A=each(integer z; 0<=z && z<array_size) { RW<int>(array_shift<int>(array,z)) };
    each(integer z; 0<=z && z<array_size) { 0<=A[z] && A[z]<=2147483647 };
    array_size==0 || A[0]+A[array_size-1]<=2147483647;
    let asc=array_size==0 || rem(A[0]+A[array_size-1],2)!=0;
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take N=RW<int>(member_shift<IntArray>(return,size)); N==array_size;
    take O=each(integer z; 0<=z && z<array_size) { RW<int>(array_shift<int>(D,z)) };
    each(integer z; 0<=z && z<array_size) { ranked(A,array_size,(asc ? z : array_size-1-z),O[z]) };
    take B=each(integer z; 0<=z && z<array_size) { RW<int>(array_shift<int>(array,z)) }; each(integer z; 0<=z && z<array_size) { B[z]==A[z] };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = array_size;
    out->data = malloc_int_array(array_size);
    int *data = out->data;
    int i;
    int t = 0;
    if (array_size == 0) {
        return out;
    }
    for (i = 0; i < array_size; i++)
    /*@ inv {array} unchanged; {array_size} unchanged; 0<array_size; !is_null(out); !is_null(data);
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take N=RW<int>(member_shift<IntArray>(out,size)); N==array_size;
        take B=each(integer z; 0<=z && z<array_size) { RW<int>(array_shift<int>(array,z)) }; each(integer z; 0<=z && z<array_size) { B[z]==A[z] };
        0<=i && i<=array_size;
        take P=each(integer z; 0<=z && z<i) { RW<int>(array_shift<int>(data,z)) };
        each(integer z; 0<=z && z<i) { P[z]==A[z] };
        take U=each(integer z; i<=z && z<array_size) { W<int>(array_shift<int>(data,z)) };
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ focus W<int>, i; @*/
        data[i] = array[i];
        /*@ focus RW<int>, i; @*/
    }
    sort_int_array(data, array_size /*@ A,A @*/) ;
    /*@ split_case array_size==1; @*/
    /*@ instantiate 0; @*/
    /*@ instantiate array_size-1; @*/
    /*@ focus RW<int>, 0; @*/
    /*@ focus RW<int>, array_size-1; @*/
    if ((array[0] + array[array_size - 1]) % 2 == 0)
    {
        for (i = 0; i < array_size / 2; i++)
        /*@ inv {array} unchanged; {array_size} unchanged; 0<array_size; !is_null(out); !is_null(data);
            take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take N=RW<int>(member_shift<IntArray>(out,size)); N==array_size;
            take B=each(integer z; 0<=z && z<array_size) { RW<int>(array_shift<int>(array,z)) }; each(integer z; 0<=z && z<array_size) { B[z]==A[z] };
            !asc; 0<=i && i<=array_size/2;
            take T=each(integer z; 0<=z && z<array_size) { RW<int>(array_shift<int>(data,z)) };
            each(integer z; 0<=z && z<array_size) { -2147483648<=T[z] && T[z]<=2147483647 && ranked(A,array_size,(z<i || array_size-1-z<i ? array_size-1-z : z),T[z]) };
        @*/
        {
            /*@ instantiate i; @*/
            /*@ instantiate array_size-1-i; @*/
            /*@ focus RW<int>, i; @*/
            /*@ focus RW<int>, array_size-1-i; @*/
            t = data[i];
            data[i] = data[array_size - 1 - i];
            data[array_size - 1 - i] = t;
            /*@ focus RW<int>, i; @*/
            /*@ focus RW<int>, array_size-1-i; @*/
        }
    }
    return out;
}
