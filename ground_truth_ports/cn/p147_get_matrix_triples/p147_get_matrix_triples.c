/*@ function (integer) hit(integer i,integer j,integer k) {
    rem((i*i-i+1 + (j*j-j+1) + (k*k-k+1)),3)==0 ? 1 : 0
} @*/
/*@ function [rec] (integer) count_k(integer i,integer j,integer k) {
    k<=j+1 ? 0 : count_k(i,j,k-1)+hit(i,j,k-1)
} @*/
/*@ function [rec] (integer) count_j(integer n,integer i,integer j) {
    j<=i+1 ? 0 : count_j(n,i,j-1)+count_k(i,j-1,n+1)
} @*/
/*@ function [rec] (integer) count_i(integer n,integer i) {
    i<=1 ? 0 : count_i(n,i-1)+count_j(n,i-1,n+1)
} @*/
int get_matrix_triples(int n)
/*@ requires 1<=n && n<=1004; ensures return==count_i(n,n+1); @*/
{
    int count = 0;
    int i;
    int j = 0;
    int k = 0;
    /*@ unfold count_i(n,1); @*/
    for (i = 1; i <= n; i++)
    /*@ inv {n} unchanged; 1<=n && n<=1004 && 1<=i && i<=n+1 && count==count_i(n,i) && 0<=count && count<=(i-1)*1010025; @*/
    {
        /*@ unfold count_i(n,i+1); @*/
        /*@ unfold count_j(n,i,i+1); @*/
        for (j = i + 1; j <= n; j++)
        /*@ inv {n} unchanged; 1<=n && n<=1004 && 1<=i && i<=n && i+1<=j && j<=n+1 && count==count_i(n,i)+count_j(n,i,j) && 0<=count && count<=(i-1)*1010025+(j-i-1)*1005 && count_i(n,i+1)==count_i(n,i)+count_j(n,i,n+1); @*/
        {
            /*@ unfold count_j(n,i,j+1); @*/
            /*@ unfold count_k(i,j,j+1); @*/
            for (k = j + 1; k <= n; k++)
            /*@ inv {n} unchanged; 1<=n && n<=1004 && 1<=i && i<=n && i<j && j<=n && j+1<=k && k<=n+1 && count==count_i(n,i)+count_j(n,i,j)+count_k(i,j,k) && 0<=count && count<=(i-1)*1010025+(j-i-1)*1005+(k-j-1) && count_i(n,i+1)==count_i(n,i)+count_j(n,i,n+1) && count_j(n,i,j+1)==count_j(n,i,j)+count_k(i,j,n+1); @*/
            {
                /*@ unfold count_k(i,j,k+1); @*/
                if (((i * i - i + 1) + (j * j - j + 1) + (k * k - k + 1)) % 3 == 0) {
                    count++;
                }
            }
        }
    }
    return count;
}
