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

/*@ function (integer) rank(integer x) {
    (2<x ? 1 : 0)+(4<x ? 1 : 0)+(6<x ? 1 : 0)+(8<x ? 1 : 0)
} @*/
IntArray *p163_generate_integers(int a,int b)
/*@ requires 0<a && a<2147483647 && 0<b && b<2147483647;
    let lo = a<b ? a : b; let hi = a<b ? b : a;
    ensures !is_null(return);
    take D = RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
        take N = RW<int>(member_shift<IntArray>(return,size)); N==rank(hi+1)-rank(lo);
    take O = each (integer j; 0<=j && j<N) { RW<int>(array_shift<int>(D,j)) };
    take V = each (integer j; N<=j && j<10) { W<int>(array_shift<int>(D,j)) };
    each (integer j; 0<=j && j<N) { O[j]==2*(rank(lo)+j+1) };
@*/
{
    int m = 0;
    IntArray *out = malloc_int_array_struct();
    out->data = (void *)0;
    out->size = 0;
    if (b<a)
    {
        m=a;a=b;b=m;
    }
    int capacity = 10;
    out->data = malloc_int_array(capacity);
    int *data = out->data;
    if (data == 0) {
        return out;
    }
    int output_size = out->size;
    int i;
    for (i=a;i<=b;i++)
    /*@ inv a==lo; b==hi; lo<=i && i<=hi+1; capacity==10;
        !is_null(out); !is_null(data); output_size==rank(i)-rank(lo); 0<=output_size && output_size<=4;
        take D = RW<int *>(member_shift<IntArray>(out,data)); D==data;
        take N = RW<int>(member_shift<IntArray>(out,size)); N==0;
        take P = each (integer j; 0<=j && j<output_size) { RW<int>(array_shift<int>(data,j)) };
        take U = each (integer j; output_size<=j && j<10) { W<int>(array_shift<int>(data,j)) };
        each (integer j; 0<=j && j<output_size) { P[j]==2*(rank(lo)+j+1) };
    @*/
    {
        /*@ assert (rank(i+1)==rank(i)+((i<10 && rem(i,2)==0) ? 1 : 0)); @*/
        if (i<10 && i%2==0) {
            /*@ assert (i==2*(rank(i)+1)); @*/
            /*@ focus W<int>, output_size; @*/
            data[output_size] = i;
            /*@ focus RW<int>, output_size; @*/
            output_size++;
        }
    }
    out->size = output_size;
    return out;
}
