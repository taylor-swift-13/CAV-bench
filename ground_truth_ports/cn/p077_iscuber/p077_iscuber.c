/*@ function (integer) magnitude(integer v) { v < 0 ? 0-v : v } @*/
/*@ function [rec] (boolean) has_cube(integer a, integer k) { k*k*k > a ? false : (k*k*k == a || has_cube(a,k+1)) } @*/
int abs(int x)
/*@ requires -2147483648 < x; ensures return == magnitude(x); @*/
{
    if (x < 0) return -x;
    else return x;
}
int iscuber(int a)
/*@ requires -2146689000 <= a && a <= 2146689000;
    ensures (return != 0) == has_cube(magnitude(a),0);
@*/
{
    int i;
    
    for (i=0;i*i*i<=abs(a);i++)
    /*@ inv {a} unchanged;
        0 <= i && i <= 1290;
        has_cube(magnitude(a),0) == has_cube(magnitude(a),i);
    @*/ {
        /*@ unfold has_cube(magnitude(a),i); @*/
        if (i*i*i==abs(a)) return 1;
    }
    /*@ unfold has_cube(magnitude(a),i); @*/
    return 0;
}
