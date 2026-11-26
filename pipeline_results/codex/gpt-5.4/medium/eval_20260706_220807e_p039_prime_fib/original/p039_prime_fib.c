int p039_prime_fib(int n)
/*@ Require 1 <= n && n <= 10
    Ensure
      (n == 1 && __return == 2) ||
      (n == 2 && __return == 3) ||
      (n == 3 && __return == 5) ||
      (n == 4 && __return == 13) ||
      (n == 5 && __return == 89) ||
      (n == 6 && __return == 233) ||
      (n == 7 && __return == 1597) ||
      (n == 8 && __return == 28657) ||
      (n == 9 && __return == 514229) ||
      (n == 10 && __return == 433494437)
*/
{
  int f1;
  int f2;
  int m;
  int count;
  int isprime;
  int w;

  f1 = 1;
  f2 = 2;
  count = 0;
  while (count < n) {
    m = f1 + f2;
    f1 = f2;
    f2 = m;
    isprime = 1;
    w = 2;
    while (w * w <= f1) {
      if (f1 % w == 0) {
        isprime = 0;
        break;
      }
      w = w + 1;
    }
    if (isprime) {
      count = count + 1;
    }
    if (count == n) {
      return f1;
    }
  }
  return 0;
}
