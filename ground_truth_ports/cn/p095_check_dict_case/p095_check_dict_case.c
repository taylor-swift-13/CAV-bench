/*@ predicate (pointer) TextRow(pointer cell,integer size,map<integer,integer> bytes,pointer ptr) {
    take P=RW<const char *>(cell); assert(P==ptr);
    take B=each(integer k; 0<=k && k<=size) { RW<char>(array_shift<char>(P,k)) };
    assert(B[size]==0); assert(each(integer k; 0<=k && k<size) { 0<B[k] && B[k]<=127 });
    assert(each(integer k; 0<=k && k<=size) { B[k]==bytes[k] });
    assert(each(integer k; 0<=k && k<size) { 0<bytes[k] && bytes[k]<=127 });
    return P;
} @*/
/*@ function (boolean) letter(integer x,boolean upper) {
    upper ? 65<=x && x<=90 : 97<=x && x<=122
} @*/
/*@ function [rec] (boolean) row_ok(map<integer,integer> row,integer size,integer j,boolean upper) {
    j>=size ? true : letter(row[j],upper) && row_ok(row,size,j+1,upper)
} @*/
/*@ function [rec] (boolean) rows_ok(map<integer,map<integer,integer> > rows,map<integer,integer> lens,integer n,integer k,boolean upper) {
    k>=n ? true : row_ok(rows[k],lens[k],0,upper) && rows_ok(rows,lens,n,k+1,upper)
} @*/
int check_dict_case(const char** keys, int dict_size)
/*@ requires cn_ghost map<integer,map<integer,integer> > rows, map<integer,integer> lens, map<integer,pointer> ptrs;
    0<=dict_size && dict_size<=100;
    take A=each(integer r; 0<=r && r<dict_size) { TextRow(array_shift<const char *>(keys,r),lens[r],rows[r],ptrs[r]) };
    each(integer r; 0<=r && r<dict_size) { 0<=lens[r] && lens[r]<=100 && rows[r][lens[r]]==0 };
    let lower=rows_ok(rows,lens,dict_size,0,false); let upper=rows_ok(rows,lens,dict_size,0,true);
    ensures return==(dict_size>0 && (lower || upper) ? 1 : 0);
    take B=each(integer r; 0<=r && r<dict_size) { TextRow(array_shift<const char *>(keys,r),lens[r],rows[r],ptrs[r]) };
@*/
{
    int islower = 0, isupper = 0;
    if (dict_size == 0) {
        return 0;
    }
    for (int k = 0; k < dict_size; k++)
    /*@ inv {keys} unchanged; {dict_size} unchanged; dict_size>0; 0<=islower && islower<=1 && 0<=isupper && isupper<=1 && islower+isupper<=1; 0<=k && k<=dict_size;
        take T=each(integer r; 0<=r && r<dict_size) { TextRow(array_shift<const char *>(keys,r),lens[r],rows[r],ptrs[r]) };
        lower==(isupper==0 && rows_ok(rows,lens,dict_size,k,false));
        upper==(islower==0 && rows_ok(rows,lens,dict_size,k,true));
    @*/
    {
        /*@ focus TextRow, k; @*/
        /*@ instantiate k; @*/
        /*@ unfold rows_ok(rows,lens,dict_size,k,false); @*/
        /*@ unfold rows_ok(rows,lens,dict_size,k,true); @*/
        const char* key = keys[k];
        /*@ instantiate 0; @*/
        /*@ focus RW<char>, 0; @*/
        for (int i = 0; key[i] != '\0'; i++)
        /*@ inv {keys} unchanged; {dict_size} unchanged; dict_size>0; 0<=islower && islower<=1 && 0<=isupper && isupper<=1 && islower+isupper<=1; 0<=k && k<dict_size; 0<=i && i<=lens[k] && lens[k]<=100;
        take S=each(integer r; 0<=r && r<dict_size && r!=k) { TextRow(array_shift<const char *>(keys,r),lens[r],rows[r],ptrs[r]) };
        take P=RW<const char *>(array_shift<const char *>(keys,k)); P==key && P==ptrs[k];
        take C=each(integer j; 0<=j && j<=lens[k] && j!=i) { RW<char>(array_shift<char>(key,j)) }; each(integer j; 0<=j && j<=lens[k] && j!=i) { C[j]==rows[k][j] };
        take Ch=RW<char>(array_shift<char>(key,i)); Ch==rows[k][i]; (Ch==0)==(i==lens[k]); rows[k][lens[k]]==0;
        each(integer j; 0<=j && j<lens[k]) { 0<rows[k][j] && rows[k][j]<=127 };
        lower==(isupper==0 && row_ok(rows[k],lens[k],i,false) && rows_ok(rows,lens,dict_size,k+1,false));
        upper==(islower==0 && row_ok(rows[k],lens[k],i,true) && rows_ok(rows,lens,dict_size,k+1,true));
        @*/
        {
            /*@ instantiate i; @*/
            /*@ unfold row_ok(rows[k],lens[k],i,false); @*/
            /*@ unfold row_ok(rows[k],lens[k],i,true); @*/
            if (key[i] < 65 || (key[i] > 90 && key[i] < 97) || key[i] > 122) {
                /*@ focus RW<char>, i; @*/
                /*@ instantiate lens[k]; @*/
                /*@ focus RW<char>, lens[k]; @*/
                /*@ focus TextRow, k; @*/
                return 0;
            }
            if (key[i] >= 65 && key[i] <= 90) isupper = 1;
            if (key[i] >= 97 && key[i] <= 122) islower = 1;
            if (isupper + islower == 2) {
                /*@ focus RW<char>, i; @*/
                /*@ instantiate lens[k]; @*/
                /*@ focus RW<char>, lens[k]; @*/
                /*@ focus TextRow, k; @*/
                return 0;
            }
            /*@ focus RW<char>, i; @*/
            /*@ focus RW<char>, i+1; @*/
            /*@ instantiate (i+1); @*/
        }
        /*@ unfold row_ok(rows[k],lens[k],lens[k],false); @*/
        /*@ unfold row_ok(rows[k],lens[k],lens[k],true); @*/
        /*@ focus RW<char>, lens[k]; @*/
        /*@ focus TextRow, k; @*/
    }
    /*@ unfold rows_ok(rows,lens,dict_size,dict_size,false); @*/
    /*@ unfold rows_ok(rows,lens,dict_size,dict_size,true); @*/
    return 1;
}
