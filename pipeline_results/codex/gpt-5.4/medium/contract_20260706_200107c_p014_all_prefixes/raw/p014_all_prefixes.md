# P014 All prefixes

## Problem (HumanEval 14)

Return vector of all prefixes from shortest to longest of the input string
>>> p014_all_prefixes("abc")
{"a", "ab", "abc"}

## Stub Function Specifications

Contract stage must preserve every helper/external function called by the reference implementation as an explicit stub with a function contract. Implement logical meaning with definition-only Coq in the companion `.v`. Do not use `Axiom`, `Parameter`, `Hypothesis`, `Admitted`, or proof-only assumptions for stub semantics.

### `strlen`

Coq model: strings are represented by `str : list Z`; memory stores `str` followed by one zero terminator via `store_string`.

Contract shape:

```c
int strlen(char *s)
/*@ With str
    Require valid_string(str) && string_length(str) < INT_MAX && store_string(s, str)
    Ensure __return == string_length(str) && store_string(s, str)
*/;
```

### `malloc` for `char **` arrays

Raw allocation pattern: `(char**)malloc((size_t)size * sizeof(char*))`. In QCP input, replace it with a typed allocator stub.

Contract shape:

```c
char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && PtrArray::undef_full(__return, size)
*/;
```

### `malloc` for `char` arrays

Raw allocation pattern: `(char*)malloc((size_t)n)`. In QCP input, replace it with a typed character-array allocator stub.

Contract shape:

```c
char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX && emp
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;
```

### `memcpy`

Coq model: `bytes` is the exact byte sequence copied from `src` into an initially undefined destination segment.

Contract shape:

```c
char *memcpy(char *dest, char *src, int n)
/*@ With bytes
    Require all_ascii(bytes) && Zlength(bytes) == n &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) * CharArray::full(src, n, bytes)
    Ensure __return == dest &&
           CharArray::full(dest, n, bytes) * CharArray::full(src, n, bytes)
*/;
```

## Reference Implementation

```c
typedef struct {
    char** data;
    int size;
} StrArray;

StrArray p014_all_prefixes(const char* str){
    StrArray out;
    int n = (int)strlen(str);
    out.size = n;
    out.data = (char**)malloc((size_t)n * sizeof(char*));
    if (out.data == NULL) {
        out.size = 0;
        return out;
    }
    for (int i=0;i<n;i++)
    {
        out.data[i] = (char*)malloc((size_t)i + 2);
        if (out.data[i] == NULL) return out;
        memcpy(out.data[i], str, (size_t)i + 1);
        out.data[i][i+1] = '\0';
    }
    return out;
}
```
