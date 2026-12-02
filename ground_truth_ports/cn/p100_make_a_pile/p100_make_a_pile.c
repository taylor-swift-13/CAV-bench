/*
Given a positive integer n, make a pile of n levels of stones.
Level i (0-indexed) has n + 2*i stones (always increments by 2).

>>> p100_make_a_pile(3) => {3, 5, 7}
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

IntArray *p100_make_a_pile(int n)
/*@ requires 1 <= n && n < 2147483647; n + 2*(n-1) <= 2147483647;
    ensures !is_null(return);
    take D = RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take N = RW<int>(member_shift<IntArray>(return,size)); N == n;
    take O = each (integer k; 0 <= k && k < n) { RW<int>(array_shift<int>(D, k)) };
    each (integer k; 0 <= k && k < n) { O[k] == n+2*k };

@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = n;
    out->data = malloc_int_array(n);
    int *data = out->data;
    int i;

    for (i = 0; i < n; i++)
    /*@ inv {n} unchanged;
        0 <= i && i <= n; !is_null(out); !is_null(data);

        take D = RW<int *>(member_shift<IntArray>(out,data)); D == data;
        take N = RW<int>(member_shift<IntArray>(out,size)); N == n;
        take P = each (integer k; 0 <= k && k < i) { RW<int>(array_shift<int>(data, k)) };
        take U = each (integer k; i <= k && k < n) { W<int>(array_shift<int>(data, k)) };
        each (integer k; 0 <= k && k < i) { P[k] == n+2*k }; @*/
        {
        /*@ focus W<int>, i; @*/
        data[i] = n + 2 * i;
        /*@ focus RW<int>, i; @*/
    }
    return out;
}
