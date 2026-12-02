/*
Return vector with elements incremented by 1.
>>> p042_incr_list({1, 2, 3})
{2, 3, 4}
*/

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

IntArray *p042_incr_list(int *l, int l_size)
/*@ requires 0 <= l_size && l_size < 2147483647;
    take A = each (integer k; 0 <= k && k < l_size) { RW<int>(array_shift<int>(l, k)) };
    each (integer k; 0 <= k && k < l_size) { -2147483648 <= A[k]+1 && A[k]+1 <= 2147483647 };
    ensures !is_null(return);
    take D = RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take N = RW<int>(member_shift<IntArray>(return,size)); N == l_size;
    take O = each (integer k; 0 <= k && k < l_size) { RW<int>(array_shift<int>(D, k)) };
    each (integer k; 0 <= k && k < l_size) { O[k] == A[k]+1 };
    take RA = each (integer k; 0 <= k && k < l_size) { RW<int>(array_shift<int>(l, k)) }; RA == A;
@*/
{
    int i;
    IntArray *out = malloc_int_array_struct();
    out->size = l_size;
    out->data = malloc_int_array(l_size);
    int *data = out->data;

    for (i = 0; i < l_size; ++i)
    /*@ inv {l_size} unchanged;
        {l} unchanged;
        0 <= i && i <= l_size; !is_null(out); !is_null(data);
        take RA = each (integer k; 0 <= k && k < l_size) { RW<int>(array_shift<int>(l, k)) }; RA == A;
        take D = RW<int *>(member_shift<IntArray>(out,data)); D == data;
        take N = RW<int>(member_shift<IntArray>(out,size)); N == l_size;
        take P = each (integer k; 0 <= k && k < i) { RW<int>(array_shift<int>(data, k)) };
        take U = each (integer k; i <= k && k < l_size) { W<int>(array_shift<int>(data, k)) };
        each (integer k; 0 <= k && k < i) { P[k] == A[k]+1 }; @*/
        {
        /*@ focus W<int>, i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        data[i] = l[i] + 1;
    }
    return out;
}
