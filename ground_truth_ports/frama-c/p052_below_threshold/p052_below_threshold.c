/*@ requires 0 <= l_size < 2147483647;
    requires \valid(l+(0..l_size-1));
    requires \initialized(l+(0..l_size-1));
    assigns \nothing;
    ensures (\result != 0) <==>
      (\forall integer k; 0 <= k < l_size ==> l[k] < t);
*/
int p052_below_threshold(int *l, int l_size, int t)
{
    int i;

    
    /*@ loop invariant 0 <= i <= l_size;
        loop invariant \forall integer k; 0 <= k < i ==> l[k] < t;
        loop assigns i;
        loop variant l_size-i;
    */
    for (i = 0; i < l_size; i++)
        if (l[i] >= t) return 0;
    return 1;
}
