# MBPP 543 Count Digits

## Problem

Write a function to add two numbers and print number of digits of sum.

## Signature

- Python: `count_digits(num1: int, num2: int) -> int`
- C entrypoint: `mbpp_543_count_digits`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert count_digits(9875,10)==(4)`
- `assert count_digits(98759853034,100)==(11)`
- `assert count_digits(1234567,500)==(7)`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 543.
- Translation note: C reference generated from the official Python implementation using a signature inferred from official tests.

## Original Python Implementation

```python
def count_digits(num1,num2):
    number=num1+num2
    count = 0
    while(number > 0):
        number = number // 10
        count = count + 1
    return count
```

## Reference Implementation

```c
int mbpp_543_count_digits(int num1, int num2) {
    int number = (num1 + num2);
    int count = 0;
    while ((number > 0)) {
        number = (number / 10);
        count = (count + 1);
    }
    return count;
}
```
