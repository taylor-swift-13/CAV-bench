/*@ assigns \nothing;
    ensures (\result != 0) <==> (8 <= n && n % 2 == 0);
*/
int p138_is_equal_to_sum_even(int n)
{
    if (n%2==0 && n>=8) return 1;
    return 0;
}
