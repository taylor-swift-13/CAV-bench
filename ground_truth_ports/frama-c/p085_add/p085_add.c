/*@ logic integer term{L}(int *a, integer n, integer j) = (a[2*j+1] % 2 == 0) ? a[2*j+1] : 0;
    logic integer prefix{L}(int *a, integer n, integer j) =
        j <= 0 ? 0 : prefix(a,n,j-1) + term(a,n,j-1);
*/
/*@ requires 1 <= lst_size < 2147483647;
    requires \valid(lst+(0..lst_size-1));
    requires \initialized(lst+(0..lst_size-1));
    requires \forall integer j; 0 <= j < lst_size/2 ==>
        -2147483648 <= prefix(lst,lst_size,j) <= 2147483647 &&
        -2147483648 <= prefix(lst,lst_size,j)+lst[2*j+1] <= 2147483647;
    assigns \nothing;
    ensures \result == prefix(lst,lst_size,lst_size/2);
*/
int p085_add(int *lst, int lst_size)
{
    int s = 0;
    int i;
    /*@ loop invariant 0 <= i <= lst_size/2;
        loop invariant s == prefix(lst,lst_size,i);
        loop assigns i,s;
        loop variant lst_size/2-i;
    */
    for (i = 0; i * 2 + 1 < lst_size; i++) {
        /*@ assert prefix(lst,lst_size,i+1) == prefix(lst,lst_size,i)+term(lst,lst_size,i); */
        if (lst[i * 2 + 1] % 2 == 0) s += lst[i * 2 + 1];
    }
    return s;
}
