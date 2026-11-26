# P012 Longest

## Problem (HumanEval 12)

Out of vector of strings, return the p012_longest one. Return the first one in case of multiple
strings of the same length. Return None in case the input vector is empty.
>>> p012_longest({})

>>> p012_longest({"a", "b", "c"})
"a"
>>> p012_longest({"a", "bb", "ccc"})
"ccc"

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

## Reference Implementation

```c
const char* p012_longest(const char** strings, int strings_size){
    const char* out = "";
    int best = -1;
    for (int i=0;i<strings_size;i++)
    {
        int len = (int)strlen(strings[i]);
        if (len > best) {
            best = len;
            out = strings[i];
        }
    }
    return out;
}
```
