# P074 Total match

## Problem (HumanEval 74)

Write a function that accepts two vectors of strings && returns the vector that has
total number of chars in the all strings of the vector less than the other vector.

if the two vectors have the same number of chars, return the first vector.

Examples
p074_total_match({}, {}) ➞ {}
p074_total_match({"hi", "admin"}, {"hI", "Hi"}) ➞ {"hI", "Hi"}
p074_total_match({"hi", "admin"}, {"hi", "hi", "admin", "project"}) ➞ {"hi", "admin"}
p074_total_match({"hi", "admin"}, {"hI", "hi", "hi"}) ➞ {"hI", "hi", "hi"}
p074_total_match({"4"}, {"1", "2", "3", "4", "5"}) ➞ {"4"}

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
typedef struct {
    const char** data;
    int size;
} StrArray;

StrArray p074_total_match(const char** lst1, int lst1_size, const char** lst2, int lst2_size){
    int num1,num2,i;
    StrArray out;
    num1=0;num2=0;
    for (i=0;i<lst1_size;i++)
        num1+=(int)strlen(lst1[i]);
    for (i=0;i<lst2_size;i++)
        num2+=(int)strlen(lst2[i]);
    if (num1>num2) {
        out.data = lst2;
        out.size = lst2_size;
        return out;
    }
    out.data = lst1;
    out.size = lst1_size;
    return out;
}
```
