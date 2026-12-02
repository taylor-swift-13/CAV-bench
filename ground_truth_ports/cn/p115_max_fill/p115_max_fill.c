/*@ predicate (pointer) WellRow(pointer cell,integer cols,map<integer,integer> values,pointer row) {
    take P=RW<int *>(cell); assert(P==row);
    take A=each(integer k; 0<=k && k<cols) { RW<int>(array_shift<int>(P,k)) };
    assert(each(integer k; 0<=k && k<cols) { A[k]==values[k] && 0<=values[k] && values[k]<=1 });
    return P;
} @*/
/*@ function [rec] (integer) water(map<integer,integer> row,integer k) {
    k<=0 ? 0 : water(row,k-1)+row[k-1]
} @*/
/*@ function (integer) trips(integer w,integer c) { w<=0 ? 0 : 1+(w-1)/c } @*/
/*@ function [rec] (integer) total_trips(map<integer,map<integer,integer> > rows,integer r,integer cols,integer cap) {
    r<=0 ? 0 : total_trips(rows,r-1,cols,cap)+trips(water(rows[r-1],cols),cap)
} @*/
int max_fill(int** grid, int grid_rows, int grid_cols, int capacity)
/*@ requires cn_ghost map<integer,map<integer,integer> > rows, map<integer,pointer> ptrs;
    1<=grid_rows && grid_rows<=100 && 1<=grid_cols && grid_cols<=100 && 1<=capacity && capacity<=10;
    take A=each(integer k; 0<=k && k<grid_rows) { WellRow(array_shift<int *>(grid,k),grid_cols,rows[k],ptrs[k]) };
    ensures (return<0 ? 0 : return)==total_trips(rows,grid_rows,grid_cols,capacity);
    take B=each(integer k; 0<=k && k<grid_rows) { WellRow(array_shift<int *>(grid,k),grid_cols,rows[k],ptrs[k]) };
@*/
{
    int out=0;
    /*@ unfold total_trips(rows,0,grid_cols,capacity); @*/
    for (int i=0;i<grid_rows;i++)
    /*@ inv {grid} unchanged; {grid_rows} unchanged; {grid_cols} unchanged; {capacity} unchanged;
        take T=each(integer k; 0<=k && k<grid_rows) { WellRow(array_shift<int *>(grid,k),grid_cols,rows[k],ptrs[k]) };
        1<=grid_rows && grid_rows<=100 && 1<=grid_cols && grid_cols<=100 && 1<=capacity && capacity<=10; 0<=i && i<=grid_rows && out==total_trips(rows,i,grid_cols,capacity) && 0<=out && out<=i*grid_cols; @*/
    {
        int sum=0;
        /*@ unfold water(rows[i],0); @*/
        /*@ unfold total_trips(rows,i+1,grid_cols,capacity); @*/
        for (int j=0;j<grid_cols;j++)
        /*@ inv {grid} unchanged; {grid_rows} unchanged; {grid_cols} unchanged; {capacity} unchanged;
        take T=each(integer k; 0<=k && k<grid_rows) { WellRow(array_shift<int *>(grid,k),grid_cols,rows[k],ptrs[k]) };
        1<=grid_rows && grid_rows<=100 && 1<=grid_cols && grid_cols<=100 && 1<=capacity && capacity<=10; 0<=i && i<=grid_rows && out==total_trips(rows,i,grid_cols,capacity) && 0<=out && out<=i*grid_cols && i<grid_rows; 0<=j && j<=grid_cols && sum==water(rows[i],j) && 0<=sum && sum<=j;
            total_trips(rows,i+1,grid_cols,capacity)==out+trips(water(rows[i],grid_cols),capacity); @*/
        {
            /*@ unfold water(rows[i],j+1); @*/
            /*@ focus WellRow, i; @*/
            /*@ focus RW<int>, j; @*/
            /*@ instantiate j; @*/
            sum+=grid[i][j];
        }
        if (sum>0)  out+=(sum-1)/capacity+1;
    }
    return out;
}
