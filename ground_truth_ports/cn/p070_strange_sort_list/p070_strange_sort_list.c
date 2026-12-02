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
function (integer) alternate(integer n,integer pos) {
    rem(pos,2)==0 ? pos/2 : n-1-pos/2
} @*/
void free_int_array(int *array, int size);
/*@ spec free_int_array(pointer array,integer size);
    requires !is_null(array); 0<=size && size<2147483647; take A=each(integer j; 0<=j && j<size) { RW<int>(array_shift<int>(array,j)) };
    ensures true;
@*/
void sort_int_array(int *array, int init_size,int size,int ascending);
/*@ spec sort_int_array(pointer array,integer init_size,integer size,integer ascending);
    requires cn_ghost map<integer,integer> a; !is_null(array); 0<=init_size && init_size<=size && size<2147483647;
    take X=each(integer j; 0<=j && j<init_size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<init_size) { X[j]==a[j] };
    take T=each(integer j; init_size<=j && j<size) { W<int>(array_shift<int>(array,j)) };
    ensures take Y=each(integer j; 0<=j && j<size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<size) { -2147483648<=Y[j] && Y[j]<=2147483647 };
    each(integer j; 0<=j && j<init_size) { ranked(a,init_size,j,Y[j]) };
@*/
IntArray *p070_strange_sort_list(int *lst, int lst_size)
/*@ requires 0<=lst_size && lst_size<2147483647; take A=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(lst,j)) }; each(integer j; 0<=j && j<lst_size) { -2147483648<=A[j] && A[j]<=2147483647 };
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data)); !is_null(D); take N=RW<int>(member_shift<IntArray>(return,size)); N==lst_size;
    take B=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(lst,j)) }; each(integer j; 0<=j && j<lst_size) { B[j]==A[j] };
    take O=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(D,j)) };
    each(integer j; 0<=j && j<lst_size) { ranked(A,lst_size,alternate(lst_size,j),O[j]) };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = lst_size;
    out->data = malloc_int_array(lst_size);
    int *data = out->data;
    int *sorted = malloc_int_array(lst_size);
    int i;
    for (i = 0; i < lst_size; i++)
    /*@ inv {lst} unchanged; {lst_size} unchanged; 0<=i && i<=lst_size; !is_null(out); !is_null(sorted);
        take D=RW<int *>(member_shift<IntArray>(out,data)); !is_null(D); take N=RW<int>(member_shift<IntArray>(out,size)); N==lst_size; D==data;
        take B=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(lst,j)) }; B==A;
        take V=each(integer j; 0<=j && j<lst_size) { W<int>(array_shift<int>(data,j)) };
        take S=each(integer j; 0<=j && j<i) { RW<int>(array_shift<int>(sorted,j)) }; each(integer j; 0<=j && j<i) { S[j]==A[j] };
        take T=each(integer j; i<=j && j<lst_size) { W<int>(array_shift<int>(sorted,j)) };
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ focus W<int>, i; @*/
        sorted[i] = lst[i];
        /*@ focus RW<int>, i; @*/
    }
    sort_int_array(sorted, lst_size, lst_size, 1 /*@ A @*/);
    for (i = 0; i < lst_size; i++)
    /*@ inv {lst} unchanged; {lst_size} unchanged; 0<=i && i<=lst_size; !is_null(out); !is_null(sorted);
        take D=RW<int *>(member_shift<IntArray>(out,data)); !is_null(D); take N=RW<int>(member_shift<IntArray>(out,size)); N==lst_size; D==data;
        take B=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(lst,j)) }; B==A;
        take S=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(sorted,j)) }; each(integer j; 0<=j && j<lst_size) { -2147483648<=S[j] && S[j]<=2147483647 };
        each(integer j; 0<=j && j<lst_size) { ranked(A,lst_size,j,S[j]) };
        take P=each(integer j; 0<=j && j<i) { RW<int>(array_shift<int>(data,j)) }; each(integer j; 0<=j && j<i) { ranked(A,lst_size,alternate(lst_size,j),P[j]) };
        take T=each(integer j; i<=j && j<lst_size) { W<int>(array_shift<int>(data,j)) };
    @*/
    {
        /*@ instantiate alternate(lst_size,i); @*/
        /*@ focus RW<int>, alternate(lst_size,i); @*/
        /*@ focus W<int>, i; @*/
        if (i % 2 == 0) {
            data[i] = sorted[i / 2];
            /*@ focus RW<int>, i; @*/
        } else {
            data[i] = sorted[lst_size - 1 - (i / 2)];
            /*@ focus RW<int>, i; @*/
        }
    }
    free_int_array(sorted, lst_size);
    return out;
}
