int strlen(char *s);
char *memcpy(char *dest,char *src,int n);
#ifdef __cerb__
[[cerb::byte]] typedef unsigned char byte;
#endif
/*@ spec strlen(pointer s);
    requires cn_ghost integer size;
        0<=size && size<2147483647;
        take B=each(integer k; 0<=k && k<size) { RW<byte>(array_shift<byte>(s,k)) };
        take nul=RW<char>(array_shift<char>(s,size)); nul==0; each(integer k; 0<=k && k<size) { is_some(B[k]) && 0<(integer)get_opt(B[k]) && (integer)get_opt(B[k])<=127 };
    ensures take R=each(integer k; 0<=k && k<size) { RW<byte>(array_shift<byte>(s,k)) };
        take end=RW<char>(array_shift<char>(s,size)); end==0; R==B; return==size;
@*/
/*@ predicate (pointer) TextRow(pointer cell,integer size,map<integer,integer> bytes,pointer ptr,map<integer,integer> flat,integer start) {
    take P=RW<char *>(cell); assert(P==ptr);
    take B=each(integer k; 0<=k && k<size) { RW<byte>(array_shift<byte>(P,k)) };
    take nul=RW<char>(array_shift<char>(P,size)); assert(nul==0); assert(each(integer k; 0<=k && k<size) { is_some(B[k]) && 0<(integer)get_opt(B[k]) && (integer)get_opt(B[k])<=127 });
    assert(each(integer k; 0<=k && k<size) { (integer)get_opt(B[k])==bytes[k] });
    assert(each(integer k; 0<=k && k<size) { 0<bytes[k] && bytes[k]<=127 });
    assert(each(integer t; 0<=t && t<size) { (integer)get_opt(B[t])==flat[start+t] });
    return P;
} @*/
/*@ predicate [rec] (boolean) BlankRows(pointer p,integer i,integer n,map<integer,integer> offsets) {
    if (i>=n) { return true; }
    else {
        let start=offsets[i];
        take row=each(integer j; 0<=j && j<offsets[i+1]-start) { W<byte>(array_shift<byte>(array_shift<char>(p,start),j)) };
        take rest=BlankRows(p,i+1,n,offsets); return true;
    }
}
predicate [rec] (boolean) CopiedRows(pointer p,integer count,map<integer,integer> offsets,map<integer,integer> flat) {
    if (count<=0) { return true; }
    else {
        take earlier=CopiedRows(p,count-1,offsets,flat);
        let start=offsets[count-1];
        take row=each(integer j; 0<=j && j<offsets[count]-start) { RW<byte>(array_shift<byte>(array_shift<char>(p,start),j)) };
        assert(each(integer j; 0<=j && j<offsets[count]-start) { is_some(row[j]) && (integer)get_opt(row[j])==flat[start+j] });
        return true;
    }
} @*/
char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires cn_ghost integer count,map<integer,integer> offsets;
    0<n && n<2147483647; 0<=count && count<=100;
    offsets[0]==0 && offsets[count]==n-1;
    each(integer j; 0<=j && j<count) { 0<=offsets[j] && offsets[j]<=offsets[j+1] && offsets[j+1]<n };
    ensures !is_null(return); has_alloc_id(return); let region=allocs[(alloc_id)return];
    region.base<=(integer)return && (integer)return+n<=region.base+region.size;
    take U=BlankRows(return,0,count,offsets);
    take end=W<char>(array_shift<char>(return,n-1));
@*/
char* concatenate(char** strings, int strings_size)
/*@ requires cn_ghost map<integer,map<integer,integer> > rows,map<integer,integer> lens,map<integer,pointer> ptrs,map<integer,integer> offset,map<integer,integer> flat;
    0<=strings_size && strings_size<=100;
    offset[0]==0;
    each(integer j; 0<=j && j<=strings_size) { 0<=offset[j] && offset[j]<=offset[strings_size] && offset[j]+1<2147483647 };
    each(integer j; 0<=j && j<strings_size) { 0<=lens[j] && lens[j]<2147483647 && rows[j][lens[j]]==0 && offset[j+1]==offset[j]+lens[j] && 0<=offset[j] && offset[j+1]<=offset[strings_size] };
    take Input=each(integer j; 0<=j && j<strings_size) { TextRow(array_shift<char *>(strings,j),lens[j],rows[j],ptrs[j],flat,offset[j]) };
    ensures take O=CopiedRows(return,strings_size,offset,flat);
    take end=RW<char>(array_shift<char>(return,offset[strings_size])); end==0;
    take Kept=each(integer j; 0<=j && j<strings_size) { TextRow(array_shift<char *>(strings,j),lens[j],rows[j],ptrs[j],flat,offset[j]) };
@*/
{
    int total = 1;
    char* out = 0;
    int k = 0;
    int len0 = 0;
    int len = 0;
    char *cur = 0;
    for (int i=0;i<strings_size;i++)
    /*@ inv {strings} unchanged; {strings_size} unchanged; 0<=i && i<=strings_size;
        total==1+offset[i]; k==0;
        take T=each(integer j; 0<=j && j<strings_size) { TextRow(array_shift<char *>(strings,j),lens[j],rows[j],ptrs[j],flat,offset[j]) };
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus TextRow, i; @*/
        cur = strings[i];
        len0 = (int)strlen(cur /*@ lens[i] @*/) ;
        /*@ instantiate i+1; @*/
        total += len0;
        /*@ focus TextRow, i; @*/
    }
    /*@ instantiate strings_size; @*/
    out = malloc_char_array(total /*@ strings_size,offset @*/);
    for (int i=0;i<strings_size;i++)
    /*@ inv {strings} unchanged; {strings_size} unchanged; 0<=i && i<=strings_size;
        total==1+offset[strings_size]; k==offset[i];
        take T=each(integer j; 0<=j && j<strings_size) { TextRow(array_shift<char *>(strings,j),lens[j],rows[j],ptrs[j],flat,offset[j]) };
        has_alloc_id(out); let region=allocs[(alloc_id)out];
        region.base<=(integer)out && (integer)out+total<=region.base+region.size;
        take P=CopiedRows(out,i,offset,flat);
        take U=BlankRows(out,i,strings_size,offset);
        take end=W<char>(array_shift<char>(out,total-1));
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus TextRow, i; @*/
        cur = strings[i];
        len = (int)strlen(cur /*@ lens[i] @*/) ;
        /*@ instantiate i+1; @*/
        /*@ unpack BlankRows(out,i,strings_size,offset); @*/
        /*@ assert (0<=len && len<total-k && k==offset[i]); @*/
        /*@ split_case (k==total-1); @*/
        /*@ split_case (len==0); @*/
        /*@ focus W<byte>, 0; @*/
        /*@ focus W<byte>, 0; @*/
        memcpy(out + k, cur, len) ;
        /*@ focus TextRow, i; @*/
        k += len;
    }
    out[k] = '\0';
    return out;
}
