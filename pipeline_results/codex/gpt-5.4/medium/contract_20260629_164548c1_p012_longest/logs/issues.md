# Contract Issues

- Semantic discrepancy in the raw reference implementation: the markdown says the empty-input result is `None`, but the provided C initializes `out` to `""`. The contract-stage rewrite returns `0` on empty input so the C behavior matches the stated problem semantics and the postcondition can express the empty case soundly.
- Gate fix during this run: the initial companion `.v` missed `From SimpleC.SL Require Import Mem SeparationLogic.`, which was needed to resolve `INT_MAX`. After adding that import, `coqc` passed.
