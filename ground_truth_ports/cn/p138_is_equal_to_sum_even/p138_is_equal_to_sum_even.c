int p138_is_equal_to_sum_even(int n)
/*@ ensures (return != 0) == (8 <= n && mod(n, 2) == 0);
@*/
{
    if (n%2==0 && n>=8) return 1;
    return 0;
}
