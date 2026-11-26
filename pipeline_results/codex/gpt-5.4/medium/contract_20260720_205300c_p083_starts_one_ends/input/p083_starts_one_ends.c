int p083_starts_one_ends(int n)
/*@ Require n <= 10
    Ensure
      (n < 1 => __return == 0) &&
      (n == 1 => __return == 1) &&
      (n == 2 => __return == 18) &&
      (n == 3 => __return == 180) &&
      (n == 4 => __return == 1800) &&
      (n == 5 => __return == 18000) &&
      (n == 6 => __return == 180000) &&
      (n == 7 => __return == 1800000) &&
      (n == 8 => __return == 18000000) &&
      (n == 9 => __return == 180000000) &&
      (n == 10 => __return == 1800000000)
*/
{
    if (n < 1) return 0;
    if (n == 1) return 1;
    int out = 18;
    for (int i = 2; i < n; i++)
        out = out * 10;
    return out;
}
