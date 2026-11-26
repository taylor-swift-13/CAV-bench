# Issues

## contract_program_mismatch_blocker

- Failure gate: active case staging before annotation/proof work.
- Target requested by runner: `p071_triangle_area`.
- Active annotated C path: `QCP_examples/CAV/verify_20260713_11272229590_p071_triangle_area/verify_20260713_11272229590_p071_triangle_area.c`.
- Observed executable content: the file has only includes and the external declaration/spec for `he_external_pow` at lines 10-13. There is no `p071_triangle_area` function definition and no `p071_triangle_area` function contract.
- Active bare dependency path: `SeparationLogic/examples/CAV/verify_20260713_11272229590_p071_triangle_area/deps/p071_triangle_area.v`.
- Observed dependency content: only imports/scope setup; no case-specific predicate or theorem content.
- Why annotation/proof cannot repair it: adding a `p071_triangle_area` function or replacing `he_external_pow` with the target would modify executable C and/or the original function contract, which is outside the Verify phase boundary. The case must return to Contract/staging/user decision with a C program and contract for the requested target.

## environment_notes

- Required QCP skill files under `.agents/skills/` were unavailable in this checkout; `.agents` exists but contains no files.
- `coqc -v` reports Coq 8.20.1 as required.
- The prescribed `linux-binary/symexec` command cannot run in this mirror because `linux-binary/symexec` does not exist.
- The prescribed dependency compile command for `deps/p071_triangle_area.v` succeeds, with warnings that this sparse checkout does not contain several library root directories.

Final Result: Fail
