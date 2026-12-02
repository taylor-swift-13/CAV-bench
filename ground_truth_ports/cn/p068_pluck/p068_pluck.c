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

/*@ function (integer) choose(map<integer,integer> a,integer prev,integer i) {
    rem(a[i],2)==0 && (prev<0 || a[i]<a[prev]) ? i : prev
}
function [rec] (integer) best(map<integer,integer> a,integer k) {
    k<=0 ? -1 : choose(a,best(a,k-1),k-1)
} @*/
IntArray *p068_pluck(int *arr, int arr_size)
/*@ requires 0<=arr_size && arr_size<2147483647;
    take A = each (integer j; 0<=j && j<arr_size) { RW<int>(array_shift<int>(arr,j)) };
    each (integer j; 0<=j && j<arr_size) { 0<=A[j] && A[j]<=2147483647 };
    ensures !is_null(return);
    take D = RW<int *>(member_shift<IntArray>(return,data)); true;
        take N = RW<int>(member_shift<IntArray>(return,size)); N==0 || N==2;
    take O = each (integer j; 0<=j && j<N) { RW<int>(array_shift<int>(D,j)) };
        take Unused = each (integer j; N<=j && j<2) { W<int>(array_shift<int>(D,j)) };
        (best(A,arr_size)<0 && N==0) || (0<=best(A,arr_size) && best(A,arr_size)<arr_size && N==2 && O[0]==A[best(A,arr_size)] && O[1]==best(A,arr_size));
    take B = each (integer j; 0<=j && j<arr_size) { RW<int>(array_shift<int>(arr,j)) }; each (integer j; 0<=j && j<arr_size) { B[j]==A[j] };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->data = malloc_int_array(2);
    out->size = 0;
    int *data = out->data;
    int i;
    /*@ unfold best(A,0); @*/
    for (i = 0; i < arr_size; i++)
    /*@ inv {arr} unchanged; {arr_size} unchanged; 0<=i && i<=arr_size; !is_null(out); !is_null(data);
        take D = RW<int *>(member_shift<IntArray>(out,data)); D==data;
        take N = RW<int>(member_shift<IntArray>(out,size)); N==0 || N==2;
        take O = each (integer j; 0<=j && j<N) { RW<int>(array_shift<int>(data,j)) };
        take Unused = each (integer j; N<=j && j<2) { W<int>(array_shift<int>(data,j)) };
        (best(A,i)<0 && N==0) || (0<=best(A,i) && best(A,i)<i && N==2 && O[0]==A[best(A,i)] && O[1]==best(A,i));
        take B = each (integer j; 0<=j && j<arr_size) { RW<int>(array_shift<int>(arr,j)) }; B==A;
    @*/
    {
        /*@ unfold best(A,i+1); @*/
        /*@ split_case best(A,i)<0; @*/
        /*@ instantiate i; @*/
        /*@ instantiate best(A,i); @*/
        /*@ focus RW<int>, i; @*/
        /*@ focus RW<int>, 0; @*/
        /*@ focus W<int>, 0; @*/
        /*@ focus W<int>, 1; @*/
        /*@ focus RW<int>, 1; @*/
        if (arr[i] % 2 == 0 && (out->size == 0 || arr[i] < data[0])) {
            data[0] = arr[i];
            data[1] = i;
            /*@ focus RW<int>, 0; @*/
        /*@ focus RW<int>, 1; @*/
            out->size = 2;
        }
    }
    return out;
}
