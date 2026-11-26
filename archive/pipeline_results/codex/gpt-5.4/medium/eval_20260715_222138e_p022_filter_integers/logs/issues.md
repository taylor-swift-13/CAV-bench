# Issues

- `../mid/humaneval/p022_filter_integers.c:27-32` The contract has no logical description of the function's mathematical effect. `Ensure emp` does not state that the result contains exactly the integer-typed elements from `values`, in order, or even what `out.size` and `out.data` mean.
- `../mid/humaneval/p022_filter_integers.c:27-30` The precondition is too weak for safety: the body reads `values[i].type` and `values[i].i` for `0 <= i < values_size`, but the contract does not require readable ownership or array validity for the `values` buffer.
- `../mid/humaneval/p022_filter_integers.c:31-32` The postcondition does not distinguish the `malloc` failure path from the success path, and does not specify returned buffer ownership, allocated length, or the relation between input contents and output contents.
- `../mid/humaneval/p022_filter_integers.c:27-32` Parameter coverage is incomplete. The contract constrains `values_size` and nullness of `values`, but says nothing about the semantic role of `values`, `out.size`, or `out.data`.
