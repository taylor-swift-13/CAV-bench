/*@ requires x > 0 && y > 0;
    assigns \nothing;
    ensures \result == (y-y%2 < x ? -1 : y-y%2);
*/
int p102_choose_num(int x, int y)
{
    if (y<x) return -1;
    if (y==x && y%2==1) return -1;
    if (y%2==1) return y-1;
    return y;
}
