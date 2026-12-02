/*@ requires 1<=n<=5; assigns \nothing; ensures (n==1 && \result==2) || (n==2 && \result==3) || (n==3 && \result==5) || (n==4 && \result==13) || (n==5 && \result==89); */
int prime_fib(int n)
{
    int f1,f2,m;
    f1=1;f2=2;
    int count=0;
    /*@ loop invariant count<n;
        loop invariant (f1==1 && f2==2 && count==0) ||
        (f1==2 && f2==3 && count==1) ||
        (f1==3 && f2==5 && count==2) ||
        (f1==5 && f2==8 && count==3) ||
        (f1==8 && f2==13 && count==3) ||
        (f1==13 && f2==21 && count==4) ||
        (f1==21 && f2==34 && count==4) ||
        (f1==34 && f2==55 && count==4) ||
        (f1==55 && f2==89 && count==4);
        loop assigns count,f1,f2,m; loop variant 145-f2; */
    while (count<n)
    {
        f1=f1+f2;
        m=f1;f1=f2;f2=m;
        int isprime=1;
        int w;
        /*@ loop invariant isprime==1;
            loop invariant (f1==2 && f2==3 && count==0 && 2<=w && w<=2) ||
        (f1==3 && f2==5 && count==1 && 2<=w && w<=2) ||
        (f1==5 && f2==8 && count==2 && 2<=w && w<=3) ||
        (f1==8 && f2==13 && count==3 && 2<=w && w<=2) ||
        (f1==13 && f2==21 && count==3 && 2<=w && w<=4) ||
        (f1==21 && f2==34 && count==4 && 2<=w && w<=3) ||
        (f1==34 && f2==55 && count==4 && 2<=w && w<=2) ||
        (f1==55 && f2==89 && count==4 && 2<=w && w<=5) ||
        (f1==89 && f2==144 && count==4 && 2<=w && w<=10);
            loop assigns w,isprime; loop variant 11-w; */
        for (w=2;w*w<=f1;w++)
            if (f1%w==0)
            {
             isprime=0; break;
            }
        if (isprime) count+=1;
        if (count==n) return f1;
    }
    return f2;
}
