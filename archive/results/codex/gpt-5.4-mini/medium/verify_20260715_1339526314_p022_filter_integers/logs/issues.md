# Issues

- `p022_filter_integers_proof_manual.v` cannot be completed against the current generated goal.
- The blocker is the return witness theorem `filter_integers_return_wit_1` in `p022_filter_integers_goal.v`.
- After `Exists output_2 output_size data_2. entailer!`, Coq leaves the spatial entailment:
  `IntArray.full types values_size_pre tags ** IntArray.full int_values values_size_pre values |- IntArray.full types_pre values_size_pre tags ** IntArray.full int_values_pre values_size_pre values`.
- `problem_22_pre_c` only states length and tag-shape facts, so it does not relate `types` to `types_pre` or `int_values` to `int_values_pre`.
- This makes the generated return entailment false as stated, so the manual proof cannot be completed without changing the generated goal or the contract/source that produced it.
