/*@ predicate ordered_prefix{L}(int *a, integer n) =
      (\forall integer j; 1 <= j < n ==> a[j-1] <= a[j]) &&
      (\forall integer j; 2 <= j < n ==> a[j] != a[j-1] || a[j] != a[j-2]);
*/
/*@ requires 1 <= lst_size < 2147483647;
    requires \valid(lst+(0..lst_size-1)) && \initialized(lst+(0..lst_size-1));
    requires \forall integer j; 0 <= j < lst_size ==> 0 <= lst[j];
    assigns \nothing;
    ensures (\result != 0) <==> ordered_prefix(lst,lst_size);
*/
int p126_is_sorted(int* lst, int lst_size)
{
    /*@ loop invariant 1 <= i <= lst_size && ordered_prefix(lst,i);
        loop assigns i;
        loop variant lst_size-i;
    */
    for (int i=1;i<lst_size;i++)
    {
        if (lst[i]<lst[i-1]) return 0;
        if (i>=2 && lst[i]==lst[i-1] && lst[i]==lst[i-2]) return 0;
    }
    return 1;
}
