/*@ requires 0 <= l_size < 2147483647;
    requires \valid(l+(0..l_size-1)) && \initialized(l+(0..l_size-1));
    requires \forall integer a,b,c; 0 <= a < b < c < l_size ==>
      (-2147483648 <= l[a]+l[b] <= 2147483647 && -2147483648 <= l[a]+l[b]+l[c] <= 2147483647);
    assigns \nothing;
    ensures (\result != 0) <==> (\exists integer a,b,c; 0 <= a < b < c < l_size && l[a]+l[b]+l[c] == 0);
*/
int p040_triples_sum_to_zero(int *l, int l_size)
{
    int i;
    int j;
    int k;
    /*@ loop invariant 0 <= i <= l_size;
            loop invariant \forall integer a,b,c; 0 <= a < b < c < l_size && (a < i) ==> l[a]+l[b]+l[c] != 0;
            loop assigns i,j,k;
            loop variant l_size-i;
        */
        for (i = 0; i < l_size; i++) {
        /*@ loop invariant i+1 <= j <= l_size;
            loop invariant \forall integer a,b,c; 0 <= a < b < c < l_size && (a < i || (a == i && b < j)) ==> l[a]+l[b]+l[c] != 0;
            loop assigns j,k;
            loop variant l_size-j;
        */
        for (j = i + 1; j < l_size; j++) {
            /*@ loop invariant j+1 <= k <= l_size;
            loop invariant \forall integer a,b,c; 0 <= a < b < c < l_size && (a < i || (a == i && b < j) || (a == i && b == j && c < k)) ==> l[a]+l[b]+l[c] != 0;
            loop assigns k;
            loop variant l_size-k;
        */
        for (k = j + 1; k < l_size; k++)
                if (l[i] + l[j] + l[k] == 0) return 1;
        }
    }
    return 0;
}
