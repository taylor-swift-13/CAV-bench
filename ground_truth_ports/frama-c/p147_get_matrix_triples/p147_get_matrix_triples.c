/*@ logic integer hit(integer i,integer j,integer k) =
    (i*i-i+1 + (j*j-j+1) + (k*k-k+1))%3==0 ? 1 : 0; */
/*@ logic integer count_k(integer i,integer j,integer k) =
    k<=j+1 ? 0 : count_k(i,j,k-1)+hit(i,j,k-1); */
/*@ logic integer count_j(integer n,integer i,integer j) =
    j<=i+1 ? 0 : count_j(n,i,j-1)+count_k(i,j-1,n+1); */
/*@ logic integer count_i(integer n,integer i) =
    i<=1 ? 0 : count_i(n,i-1)+count_j(n,i-1,n+1); */
/*@ requires 1<=n<=1004; assigns \nothing; ensures \result==count_i(n,n+1); */
int get_matrix_triples(int n)
{
    int count = 0;
    int i;
    int j = 0;
    int k = 0;
    /*@ loop invariant 1<=n && n<=1004 && 1<=i && i<=n+1 && count==count_i(n,i) && 0<=count && count<=(i-1)*1010025;
        loop assigns i,j,k,count; loop variant n+1-i; */
    for (i = 1; i <= n; i++) {
        /*@ loop invariant 1<=n && n<=1004 && 1<=i && i<=n && i+1<=j && j<=n+1 && count==count_i(n,i)+count_j(n,i,j) && 0<=count && count<=(i-1)*1010025+(j-i-1)*1005;
            loop assigns j,k,count; loop variant n+1-j; */
        for (j = i + 1; j <= n; j++) {
            /*@ loop invariant 1<=n && n<=1004 && 1<=i && i<=n && i<j && j<=n && j+1<=k && k<=n+1 && count==count_i(n,i)+count_j(n,i,j)+count_k(i,j,k) && 0<=count && count<=(i-1)*1010025+(j-i-1)*1005+(k-j-1);
                loop assigns k,count; loop variant n+1-k; */
            for (k = j + 1; k <= n; k++) {
                if (((i * i - i + 1) + (j * j - j + 1) + (k * k - k + 1)) % 3 == 0) {
                    count++;
                }
            }
        }
    }
    return count;
}
