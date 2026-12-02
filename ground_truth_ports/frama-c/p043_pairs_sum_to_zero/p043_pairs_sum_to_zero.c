/*@ requires 0 <= l_size < 2147483647;
    requires \valid(l+(0..l_size-1)) && \initialized(l+(0..l_size-1));
    requires \forall integer a,b; 0 <= a < b < l_size ==>
      (-2147483648 <= l[a]+l[b] <= 2147483647 && -2147483648 <= l[a]+l[b] <= 2147483647);
    assigns \nothing;
    ensures (\result != 0) <==> (\exists integer a,b; 0 <= a < b < l_size && l[a]+l[b] == 0);
*/
int p043_pairs_sum_to_zero(int *l, int l_size)
{
    int i;
    int j;
    
    /*@ loop invariant 0 <= i <= l_size;
            loop invariant \forall integer a,b; 0 <= a < b < l_size && (a < i) ==> l[a]+l[b] != 0;
            loop assigns i,j;
            loop variant l_size-i;
        */
        for (i = 0; i < l_size; i++) {
        
        /*@ loop invariant i+1 <= j <= l_size;
            loop invariant \forall integer a,b; 0 <= a < b < l_size && (a < i || (a == i && b < j)) ==> l[a]+l[b] != 0;
            loop assigns j;
            loop variant l_size-j;
        */
        for (j = i + 1; j < l_size; j++)
            if (l[i] + l[j] == 0) return 1;
    }
    return 0;
}
