/*@ function [rec] (integer) factorial(integer k) { k <= 1 ? 1 : k*factorial(k-1) } @*/
/*@ function [rec] (integer) factorial_product(integer k) { k <= 0 ? 1 : factorial_product(k-1)*factorial(k) } @*/
long long p139_special_factorial(int n)
/*@ requires 1 <= n && n <= 8;
    ensures return == factorial_product(n);
@*/
{
    long long fact=1,bfact=1;
    int i;
    
    /*@ unfold factorial(0); @*/
    /*@ unfold factorial_product(0); @*/
    /*@ unfold factorial(1); @*/
    /*@ unfold factorial_product(1); @*/
    /*@ unfold factorial(2); @*/
    /*@ unfold factorial_product(2); @*/
    /*@ unfold factorial(3); @*/
    /*@ unfold factorial_product(3); @*/
    /*@ unfold factorial(4); @*/
    /*@ unfold factorial_product(4); @*/
    /*@ unfold factorial(5); @*/
    /*@ unfold factorial_product(5); @*/
    /*@ unfold factorial(6); @*/
    /*@ unfold factorial_product(6); @*/
    /*@ unfold factorial(7); @*/
    /*@ unfold factorial_product(7); @*/
    /*@ unfold factorial(8); @*/
    /*@ unfold factorial_product(8); @*/
    for (i=1;i<=n;i++)
    /*@ inv 1 <= i && i <= n+1;
        fact == factorial(i-1);
        bfact == factorial_product(i-1);
        {n} unchanged;
        i != 1 || (fact == 1 && bfact == 1);
        i != 2 || (fact == 1 && bfact == 1);
        i != 3 || (fact == 2 && bfact == 2);
        i != 4 || (fact == 6 && bfact == 12);
        i != 5 || (fact == 24 && bfact == 288);
        i != 6 || (fact == 120 && bfact == 34560);
        i != 7 || (fact == 720 && bfact == 24883200);
        i != 8 || (fact == 5040 && bfact == 125411328000);
    @*/ {
        /*@ unfold factorial(i); @*/
        /*@ unfold factorial_product(i); @*/
        /*@ split_case i == 1; @*/
        /*@ split_case i == 2; @*/
        /*@ split_case i == 3; @*/
        /*@ split_case i == 4; @*/
        /*@ split_case i == 5; @*/
        /*@ split_case i == 6; @*/
        /*@ split_case i == 7; @*/
        fact=fact*i;
        bfact=bfact*fact;
    }
    return bfact;
}
