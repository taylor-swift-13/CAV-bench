/*@ logic integer natural_power(integer n, integer k) = k <= 0 ? 1 : n*natural_power(n,k-1); */
/*@ requires 1 <= x && 1 <= n && x*n <= 2147483647;
    assigns \nothing;
    ensures (\result != 0) <==> (\exists integer k; k >= 0 && x == natural_power(n,k));
*/
int p076_is_simple_power(int x, int n)
{
    int p=1,count=0;
    
    /*@ loop invariant 1 <= p;
        loop invariant 0 <= count && count <= 100;
        loop invariant n != 1 || p == 1;
        loop invariant count == 0 || n != 1 || x != 1;
        loop invariant n == 1 || count < 1 || p >= 2;
        loop invariant n == 1 || count < 2 || p >= 4;
        loop invariant n == 1 || count < 3 || p >= 8;
        loop invariant n == 1 || count < 4 || p >= 16;
        loop invariant n == 1 || count < 5 || p >= 32;
        loop invariant n == 1 || count < 6 || p >= 64;
        loop invariant n == 1 || count < 7 || p >= 128;
        loop invariant n == 1 || count < 8 || p >= 256;
        loop invariant n == 1 || count < 9 || p >= 512;
        loop invariant n == 1 || count < 10 || p >= 1024;
        loop invariant n == 1 || count < 11 || p >= 2048;
        loop invariant n == 1 || count < 12 || p >= 4096;
        loop invariant n == 1 || count < 13 || p >= 8192;
        loop invariant n == 1 || count < 14 || p >= 16384;
        loop invariant n == 1 || count < 15 || p >= 32768;
        loop invariant n == 1 || count < 16 || p >= 65536;
        loop invariant n == 1 || count < 17 || p >= 131072;
        loop invariant n == 1 || count < 18 || p >= 262144;
        loop invariant n == 1 || count < 19 || p >= 524288;
        loop invariant n == 1 || count < 20 || p >= 1048576;
        loop invariant n == 1 || count < 21 || p >= 2097152;
        loop invariant n == 1 || count < 22 || p >= 4194304;
        loop invariant n == 1 || count < 23 || p >= 8388608;
        loop invariant n == 1 || count < 24 || p >= 16777216;
        loop invariant n == 1 || count < 25 || p >= 33554432;
        loop invariant n == 1 || count < 26 || p >= 67108864;
        loop invariant n == 1 || count < 27 || p >= 134217728;
        loop invariant n == 1 || count < 28 || p >= 268435456;
        loop invariant n == 1 || count < 29 || p >= 536870912;
        loop invariant n == 1 || count < 30 || p >= 1073741824;
        loop invariant p == natural_power(n,count);
        loop invariant \forall integer k; 0 <= k < count ==> natural_power(n,k) != x;
        loop assigns count,p;
        loop variant 100-count;
    */
    while (p<=x && count<100) {
        if (p==x) return 1;
        p=p*n;count+=1;
    }
    return 0;
}
