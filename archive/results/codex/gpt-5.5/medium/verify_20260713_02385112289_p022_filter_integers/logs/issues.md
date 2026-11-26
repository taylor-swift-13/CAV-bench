# Issues

- QCP parser rejected standard angle includes. Replaced them with the local verification headers used by QCP examples and added `int_array_def.h`.
- QCP had no declaration for `malloc`; added a narrow zero-size specification matching the verified `values_size == 0` contract path.
- QCP could not symbolically execute direct return of a local struct aggregate. Introduced `make_IntArray` as a specified constructor and provided a concrete C body preserving the target function's return construction.
- QCP rejected side-effecting subscript syntax `out_size++`; split it into assignment followed by increment.
- `p022_filter_integers_proof_manual.v` is empty after symexec, so there were no manual VC obligations to prove.

Final Result: Success
