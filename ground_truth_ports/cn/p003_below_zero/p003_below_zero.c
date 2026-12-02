/*@ function [rec] (boolean) safe_sums(map<integer,integer> a, integer i, integer n, integer balance) {
    i >= n ? true : -2147483648 <= balance+a[i] && balance+a[i] <= 2147483647 &&
        safe_sums(a,i+1,n,balance+a[i])
}
function [rec] (boolean) has_negative(map<integer,integer> a, integer i, integer n, integer balance) {
    i >= n ? false : balance+a[i] < 0 || has_negative(a,i+1,n,balance+a[i])
} @*/
int p003_below_zero(int *operations, int operations_size)
/*@ requires 0 <= operations_size && operations_size < 2147483647;
    take A = each (integer k; 0 <= k && k < operations_size) {RW<int>(array_shift<int>(operations,k))}; safe_sums(A,0,operations_size,0);
    each (integer k; 0 <= k && k < operations_size) { -2147483648 <= A[k] && A[k] <= 2147483647 };
    ensures take B = each (integer k; 0 <= k && k < operations_size) {RW<int>(array_shift<int>(operations,k))}; B == A;
    (return != 0) == has_negative(A,0,operations_size,0);
@*/
{
    int num = 0;
    int i;
    for (i = 0; i < operations_size; i++)
    /*@ inv {operations} unchanged; {operations_size} unchanged;
        take B = each (integer k; 0 <= k && k < operations_size) {RW<int>(array_shift<int>(operations,k))}; B == A; 0 <= i && i <= operations_size;
        safe_sums(A,i,operations_size,num);
        has_negative(A,0,operations_size,0) == has_negative(A,i,operations_size,num);
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ unfold safe_sums(A,i,operations_size,num); @*/
        /*@ unfold has_negative(A,i,operations_size,num); @*/
        num += operations[i];
        if (num < 0) {
            return 1;
        }
    }
    /*@ unfold has_negative(A,i,operations_size,num); @*/
    return 0;
}
