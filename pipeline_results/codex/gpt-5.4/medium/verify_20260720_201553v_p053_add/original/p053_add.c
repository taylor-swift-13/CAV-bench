int p053_add(int x, int y)
/*@ Require
      INT_MIN <= x + y && x + y <= INT_MAX && emp
    Ensure
      __return == x + y && emp
 */
{
    return x + y;
}
