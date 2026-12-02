int *malloc_int_array(int size);
/*@ spec malloc_int_array(integer size);
    requires 0<=size && size<2147483647;
    ensures !is_null(return); take U=each(integer z; 0<=z && z<size) { W<int>(array_shift<int>(return,z)) };
@*/
void free_int_array(int *array,int init_size,int size);
/*@ spec free_int_array(pointer array,integer init_size,integer size);
    requires !is_null(array); 0<=init_size && init_size<=size && size<2147483647;
        take P=each(integer z; 0<=z && z<init_size) { RW<int>(array_shift<int>(array,z)) }; take U=each(integer z; init_size<=z && z<size) { W<int>(array_shift<int>(array,z)) };
    ensures true;
@*/

int p069_search(int* lst, int lst_size)
/*@ requires cn_ghost map<integer,integer> keys,map<integer,integer> pos,map<integer,integer> size,map<integer,map<integer,integer> > counts,map<integer,integer> best;
    0<lst_size && lst_size<2147483647;
    take A=each(integer z; 0<=z && z<lst_size) { RW<int>(array_shift<int>(lst,z)) };
    each(integer z; 0<=z && z<lst_size) { 0<A[z] && A[z]<2147483647 && counts[0][z]==0 };
    size[0]==0 && best[0]==-1;
    each(integer z; 0<=z && z<size[lst_size]) { pos[keys[z]]==z };
    each(integer t; 0<=t && t<=lst_size) { 0<=size[t] && size[t]<=t && size[t]<=size[lst_size] && (best[t]==-1 || (0<best[t] && best[t]<2147483647)) };
    each(integer t; 0<=t && t<lst_size) {
        let x=A[t]; let r=pos[x]; let old=counts[t][r]; let fresh=r==size[t];
        0<=r && r<=size[t] && keys[r]==x && 0<=old && old<=t && (fresh ? old==0 : old>0) &&
        size[t+1]==size[t]+(fresh ? 1 : 0) && counts[t+1]==counts[t][r: old+1] &&
        best[t+1]==(old+1>=x && x>best[t] ? x : best[t]) };
    ensures return==best[lst_size];
    take B=each(integer z; 0<=z && z<lst_size) { RW<int>(array_shift<int>(lst,z)) };
    each(integer z; 0<=z && z<lst_size) { B[z]==A[z] };
@*/
{
    int* vals;
    int* cnts;
    int freq_size = 0;
    int max = -1;
    vals = malloc_int_array(lst_size);
    cnts = malloc_int_array(lst_size);
    if (vals == 0 || cnts == 0) {
        return -1;
    }
    int i;
    int current = 0;
    int has = 0;
    int j = 0;
    /*@ instantiate 0; @*/
    for (i=0; i<lst_size; i++)
    /*@ inv {lst} unchanged; {lst_size} unchanged; !is_null(vals) && !is_null(cnts); 0<=freq_size && freq_size<=i && freq_size==size[i]; max==best[i]; 0<=i && i<=lst_size;
        take B=each(integer z; 0<=z && z<lst_size) { RW<int>(array_shift<int>(lst,z)) }; each(integer z; 0<=z && z<lst_size) { B[z]==A[z] };
        take V=each(integer z; 0<=z && z<freq_size) { RW<int>(array_shift<int>(vals,z)) }; each(integer z; 0<=z && z<freq_size) { V[z]==keys[z] };
        take U=each(integer z; freq_size<=z && z<lst_size) { W<int>(array_shift<int>(vals,z)) };
        take C=each(integer z; 0<=z && z<freq_size) { RW<int>(array_shift<int>(cnts,z)) }; each(integer z; 0<=z && z<freq_size) { C[z]==counts[i][z] };
        take T=each(integer z; freq_size<=z && z<lst_size) { W<int>(array_shift<int>(cnts,z)) };
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        current = lst[i];
        /*@ focus RW<int>, i; @*/
        has = 0;
        for (j=0; j<freq_size; j++)
        /*@ inv {lst} unchanged; {lst_size} unchanged; !is_null(vals) && !is_null(cnts); 0<=freq_size && freq_size<=i && freq_size==size[i]; max==best[i]; 0<=i && i<lst_size; current==A[i] && has==0 && 0<=j && j<=pos[current] && j<=freq_size;
            take B=each(integer z; 0<=z && z<lst_size) { RW<int>(array_shift<int>(lst,z)) }; each(integer z; 0<=z && z<lst_size) { B[z]==A[z] };
            take V=each(integer z; 0<=z && z<freq_size) { RW<int>(array_shift<int>(vals,z)) }; each(integer z; 0<=z && z<freq_size) { V[z]==keys[z] };
            take U=each(integer z; freq_size<=z && z<lst_size) { W<int>(array_shift<int>(vals,z)) };
            take C=each(integer z; 0<=z && z<freq_size) { RW<int>(array_shift<int>(cnts,z)) }; each(integer z; 0<=z && z<freq_size) { C[z]==counts[i][z] };
            take T=each(integer z; freq_size<=z && z<lst_size) { W<int>(array_shift<int>(cnts,z)) };
        @*/
        {
            /*@ instantiate i; @*/
            /*@ instantiate j; @*/
            /*@ focus RW<int>, j; @*/
            if (current==vals[j])
            {
                /*@ instantiate j; @*/
                /*@ focus RW<int>, j; @*/
                cnts[j]+=1;
                has=1;
                if (cnts[j]>=vals[j] && vals[j]>max) max=vals[j];
                /*@ focus RW<int>, j; @*/
                break;
            }
        }
        /*@ instantiate i; @*/
        if (has == 0)
        {
            /*@ focus W<int>, freq_size; @*/
            vals[freq_size]=current;
            /*@ focus W<int>, freq_size; @*/
            cnts[freq_size]=1;
            /*@ focus RW<int>, freq_size; @*/
            freq_size += 1;
            if (max==-1 && current==1) max=1;
        }
    }
    free_int_array(vals, freq_size, lst_size);
    free_int_array(cnts, freq_size, lst_size);
    return max;
}
