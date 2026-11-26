int p077_iscuber(int a)
/*@ Require
      INT_MIN <= a && a <= INT_MAX && emp
    Ensure
      ((__return == 1 && (exists (k : Z), a == k * k * k)) ||
       (__return == 0 && (! (exists (k : Z), a == k * k * k)))) && emp
 */
{
  int i;

  if (a >= 0) {
    for (i = 0; i <= 1290; ++i) {
      int cube = i * i * i;
      if (cube == a) {
        return 1;
      }
      if (cube > a) {
        return 0;
      }
    }
  } else {
    for (i = 0; i <= 1290; ++i) {
      int cube = -(i * i * i);
      if (cube == a) {
        return 1;
      }
      if (cube < a) {
        return 0;
      }
    }
  }

  return 0;
}
