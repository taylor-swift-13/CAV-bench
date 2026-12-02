int p102_choose_num(int x, int y)
/*@ requires x > 0 && y > 0;
    ensures let largest_even = y - mod(y,2);
            return == (largest_even < x ? -1 : largest_even);
@*/
{
    if (y<x) return -1;
    if (y==x && y%2==1) return -1;
    if (y%2==1) return y-1;
    return y;
}
