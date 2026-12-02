/*@ function [rec] (boolean) power_from(integer x, integer n, integer p) { p == x || (n > 1 && 0 < p && p < x && power_from(x,n,p*n)) } @*/
int p076_is_simple_power(int x, int n)
/*@ requires 1 <= x && 1 <= n && x*n <= 2147483647;
    ensures (return != 0) == power_from(x,n,1);
@*/
{
    int p=1,count=0;
    
    while (p<=x && count<100)
    /*@ inv 1 <= p;
        0 <= count && count <= 100;
        n != 1 || p == 1;
        count == 0 || n != 1 || x != 1;
        n == 1 || count < 1 || p >= 2;
        n == 1 || count < 2 || p >= 4;
        n == 1 || count < 3 || p >= 8;
        n == 1 || count < 4 || p >= 16;
        n == 1 || count < 5 || p >= 32;
        n == 1 || count < 6 || p >= 64;
        n == 1 || count < 7 || p >= 128;
        n == 1 || count < 8 || p >= 256;
        n == 1 || count < 9 || p >= 512;
        n == 1 || count < 10 || p >= 1024;
        n == 1 || count < 11 || p >= 2048;
        n == 1 || count < 12 || p >= 4096;
        n == 1 || count < 13 || p >= 8192;
        n == 1 || count < 14 || p >= 16384;
        n == 1 || count < 15 || p >= 32768;
        n == 1 || count < 16 || p >= 65536;
        n == 1 || count < 17 || p >= 131072;
        n == 1 || count < 18 || p >= 262144;
        n == 1 || count < 19 || p >= 524288;
        n == 1 || count < 20 || p >= 1048576;
        n == 1 || count < 21 || p >= 2097152;
        n == 1 || count < 22 || p >= 4194304;
        n == 1 || count < 23 || p >= 8388608;
        n == 1 || count < 24 || p >= 16777216;
        n == 1 || count < 25 || p >= 33554432;
        n == 1 || count < 26 || p >= 67108864;
        n == 1 || count < 27 || p >= 134217728;
        n == 1 || count < 28 || p >= 268435456;
        n == 1 || count < 29 || p >= 536870912;
        n == 1 || count < 30 || p >= 1073741824;
        {x} unchanged;
        {n} unchanged;
        power_from(x,n,1) == power_from(x,n,p);
    @*/ {
        /*@ unfold power_from(x,n,p); @*/
        if (p==x) return 1;
        p=p*n;count+=1;
    }
    /*@ unfold power_from(x,n,p); @*/
    return 0;
}
