/*@ logic integer water{L}(int *row, integer n) =
    n <= 0 ? 0 : water(row,n-1) + row[n-1]; */
/*@ logic integer lifts(integer units, integer capacity) =
    units <= 0 ? 0 : 1 + (units-1)/capacity; */
/*@ logic integer total_lifts{L}(int **grid, integer n, integer cols, integer capacity) =
    n <= 0 ? 0 : total_lifts(grid,n-1,cols,capacity)
                 + lifts(water(grid[n-1],cols),capacity); */
/*@ requires 1 <= grid_rows <= 100 && 1 <= grid_cols <= 100 && 1 <= capacity <= 10;
    requires \valid(grid+(0..grid_rows-1)) && \initialized(grid+(0..grid_rows-1));
    requires \forall integer i; 0 <= i < grid_rows ==>
      \valid(grid[i]+(0..grid_cols-1));
    requires \forall integer i; 0 <= i < grid_rows ==> \initialized(grid[i]+(0..grid_cols-1));
    requires \forall integer i,j; 0 <= i < grid_rows && 0 <= j < grid_cols ==> \valid_read(grid[i]+j);
    requires \forall integer i; 0 <= i < grid_rows ==>
      \separated(grid+(0..grid_rows-1),grid[i]+(0..grid_cols-1));
    requires \forall integer i,j; 0 <= i < j < grid_rows ==>
      \separated(grid[i]+(0..grid_cols-1),grid[j]+(0..grid_cols-1));
    requires \forall integer i,j; 0<=i<grid_rows && 0<=j<grid_cols ==> 0<=grid[i][j]<=1;
    assigns \nothing;
    ensures (\result>=0 ? \result : 0) == total_lifts(grid,grid_rows,grid_cols,capacity);
*/
int max_fill(int** grid, int grid_rows, int grid_cols, int capacity)
{
    int out=0;
    /*@ loop invariant 0<=i<=grid_rows;
        loop invariant out==total_lifts(grid,i,grid_cols,capacity);
        loop invariant 0<=out<=i*grid_cols;
        loop assigns i,out; loop variant grid_rows-i; */
    for (int i=0;i<grid_rows;i++)
    {
        int sum=0;
        /*@ loop invariant 0<=j<=grid_cols;
            loop invariant sum==water(grid[i],j) && 0<=sum<=j;
            loop assigns j,sum; loop variant grid_cols-j; */
        for (int j=0;j<grid_cols;j++)
            sum+=grid[i][j];
        if (sum>0)  out+=(sum-1)/capacity+1;
    }
    return out;
}
