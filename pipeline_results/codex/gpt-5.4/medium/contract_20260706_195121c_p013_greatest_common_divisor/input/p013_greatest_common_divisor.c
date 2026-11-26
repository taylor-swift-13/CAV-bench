
/*@ Extern Coq (Zgcd: Z -> Z -> Z) */

int p013_greatest_common_divisor(int a, int b)
/*@ Require
      0 < a && a <= INT_MAX &&
      0 < b && b <= INT_MAX
    Ensure
      __return == Zgcd(a, b)
*/
{
    int out, m;
    while (1) {
        if (a < b) {
            m = a;
            a = b;
            b = m;
        }
        a = a % b;
        if (a == 0) return b;
    }
}
