/*@ function [rec] (boolean) below_from(map<integer, integer> a,
        integer i, integer n, integer t) {
    i >= n ? true : (a[i] < t && below_from(a, i+1, n, t))
} @*/

int p052_below_threshold(int *l, int l_size, int t)
/*@ requires 0 <= l_size && l_size < 2147483647;
             take A = each (integer k; 0 <= k && k < l_size)
               {RW<int>(array_shift<int>(l,k))};
    ensures take B = each (integer k; 0 <= k && k < l_size)
               {RW<int>(array_shift<int>(l,k))};
            B == A;
            (return != 0) == below_from(A, 0, l_size, t);
@*/
{
    int i;

    
    for (i = 0; i < l_size; i++)
        /*@ inv take B = each (integer k; 0 <= k && k < l_size)
                {RW<int>(array_shift<int>(l,k))};
            B == A;
            0 <= i && i <= l_size;
            below_from(A, 0, l_size, t) == below_from(A, i, l_size, t);
            {l} unchanged; {l_size} unchanged; {t} unchanged;
        @*/
    {
        /*@ unfold below_from(A, i, l_size, t); @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        if (l[i] >= t) return 0;
    }
    /*@ unfold below_from(A, i, l_size, t); @*/
    return 1;
}
