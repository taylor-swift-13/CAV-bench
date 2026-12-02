/*@ logic integer multiplicity{L}(int *a,integer n,integer x) =
      n<=0 ? 0 : multiplicity(a,n-1,x)+(a[n-1]==x ? 1 : 0);
    predicate member_val{L}(int *a,integer n,integer x) =
      \exists integer j; 0<=j<n && a[j]==x;
    predicate next_value{L}(int *a,integer n,integer v) =
      (v == -1 && (\forall integer x,y; member_val(a,n,x) && member_val(a,n,y) ==> x==y)) ||
      (\exists integer m; member_val(a,n,m) && member_val(a,n,v) && m<v &&
         (\forall integer x; member_val(a,n,x) ==> m<=x) &&
         (\forall integer x; member_val(a,n,x) && m<x ==> v<=x));
*/
/*@ requires array!=\null && 0<=init_size<=size<2147483647;
    requires \valid(array+(0..size-1)) && \initialized(array+(0..init_size-1));
    assigns array[0..size-1];
    ensures \initialized(array+(0..size-1));
    ensures \forall integer x; multiplicity{Pre}(array,init_size,x)==multiplicity{Post}(array,init_size,x);
    ensures \forall integer x; member_val{Pre}(array,init_size,x) <==> member_val{Post}(array,init_size,x);
    ensures ascending!=0 ==> (\forall integer j,k; 0<=j<k<init_size ==> array[j]<=array[k]);
*/
void sort_int_array(int *array, int init_size, int size, int ascending);
/*@ requires 0<=lst_size<2147483647;
    requires lst_size>1 ==> lst!=\null;
    requires \valid(lst+(0..lst_size-1)) && \initialized(lst+(0..lst_size-1));
    assigns lst[0..lst_size-1];
    ensures \initialized(lst+(0..lst_size-1));
    ensures next_value{Pre}(lst,lst_size,\result);
*/
int p090_next_smallest(int *lst, int lst_size)
{
    int i;
    if (lst_size <= 1) {
        return -1;
    }
    sort_int_array(lst, lst_size, lst_size, 1);
    /*@ loop invariant 1<=i<=lst_size;
        loop invariant \forall integer k; 0<=k<i ==> lst[k]==lst[0];
        loop assigns i; loop variant lst_size-i; */
    for (i = 1; i < lst_size; i++) {
        if (lst[i] != lst[i - 1]) {
            /*@ assert lst[0]<lst[i]; */
            /*@ assert \forall integer k; 0<=k<lst_size ==> lst[k]==lst[0] || lst[i]<=lst[k]; */
            /*@ assert \forall integer x; member_val(lst,lst_size,x) ==> lst[0]<=x; */
            /*@ assert \forall integer x; member_val(lst,lst_size,x) && lst[0]<x ==> lst[i]<=x; */
            return lst[i];
        }
    }
    return -1;
}
