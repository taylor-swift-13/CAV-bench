# P028 Concatenate

## Problem (HumanEval 28)

Concatenate vector of strings into a single string
>>> p028_concatenate({})
""
>>> p028_concatenate({"a", "b", "c"})
"abc"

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
char* p028_concatenate(char** strings, int strings_size){
    int total = 1;
    char* out;
    int k = 0;
    for (int i=0;i<strings_size;i++) total += (int)strlen(strings[i]);
    out = (char*)malloc((size_t)total);
    if (out == NULL) return NULL;
    for (int i=0;i<strings_size;i++) {
        int len = (int)strlen(strings[i]);
        memcpy(out + k, strings[i], (size_t)len);
        k += len;
    }
    out[k] = '\0';
    return out;
}
```
