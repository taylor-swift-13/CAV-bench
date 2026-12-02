/*@ logic integer prefix{L}(int *a, integer j) =
        j <= 0 ? 0 : prefix(a,j-1) + a[j-1];
*/
/*@ requires 0 <= operations_size < 2147483647;
    requires \valid(operations+(0..operations_size-1));
    requires \initialized(operations+(0..operations_size-1));
    requires \forall integer j; 1 <= j <= operations_size ==>
        -2147483648 <= prefix(operations,j) <= 2147483647;
    assigns \nothing;
    ensures (\result != 0) <==> (\exists integer j; 1 <= j <= operations_size && prefix(operations,j) < 0);
*/
int p003_below_zero(int *operations, int operations_size)
{
    int num = 0;
    int i;
    /*@ loop invariant 0 <= i <= operations_size;
        loop invariant num == prefix(operations,i);
        loop invariant \forall integer j; 1 <= j <= i ==> 0 <= prefix(operations,j);
        loop assigns i,num;
        loop variant operations_size-i;
    */
    for (i = 0; i < operations_size; i++) {
        /*@ assert prefix(operations,i+1) == prefix(operations,i)+operations[i]; */
        num += operations[i];
        if (num < 0) {
            return 1;
        }
    }
    return 0;
}
