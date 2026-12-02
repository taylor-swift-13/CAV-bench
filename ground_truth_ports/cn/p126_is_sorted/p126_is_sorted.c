/*@ function [rec] (boolean) ordered_from(map<integer,integer> a, integer i, integer n) {
      i >= n ? true : a[i-1] <= a[i] && (i < 2 || a[i] != a[i-1] || a[i] != a[i-2])
                      && ordered_from(a,i+1,n)
} @*/
int p126_is_sorted(int* lst, int lst_size)
/*@ requires 1 <= lst_size && lst_size < 2147483647;
        take A = each (integer k; 0 <= k && k < lst_size) { RW<int>(array_shift<int>(lst,k)) };
        each (integer k; 0 <= k && k < lst_size) { 0 <= A[k] };
    ensures take B = each (integer k; 0 <= k && k < lst_size) { RW<int>(array_shift<int>(lst,k)) }; B == A;
        (return != 0) == ordered_from(A,1,lst_size);
@*/
{
    for (int i=1;i<lst_size;i++)
    /*@ inv take B = each (integer k; 0 <= k && k < lst_size) { RW<int>(array_shift<int>(lst,k)) }; B == A;
        {lst} unchanged; {lst_size} unchanged; 1 <= i && i <= lst_size;
        ordered_from(A,1,lst_size) == ordered_from(A,i,lst_size); @*/
    {
        /*@ unfold ordered_from(A,i,lst_size); @*/
        /*@ focus RW<int>, i; @*/
        /*@ focus RW<int>, i-1; @*/
        /*@ instantiate i; @*/
        /*@ instantiate i-1; @*/
        if (lst[i]<lst[i-1]) return 0;
        /*@ focus RW<int>, i-2; @*/
        /*@ instantiate i-2; @*/
        if (i>=2 && lst[i]==lst[i-1] && lst[i]==lst[i-2]) return 0;
    }
    /*@ unfold ordered_from(A,lst_size,lst_size); @*/
    return 1;
}
