# Issues

## Resolved

- Missing loop invariant in `p066_digitSum`.
  - Symptom: active C only had function-level contract; symexec needed a loop invariant for the prefix sum.
  - Fix: added a predicate-first invariant stating `sum == sum_upper_upto(i, l)`, preserving `CharArray::full`, input range facts, nonzero string facts, and `digit_sum_int_range(l)`.
  - Annotation quality gate: passed via `annotation-subagent`; no staged spec change required.

- Manual proof obligations generated after symexec.
  - Witnesses: `p066_digitSum_safety_wit_5`, `p066_digitSum_entail_wit_1`, `p066_digitSum_entail_wit_2_1`, `p066_digitSum_entail_wit_2_2`, `p066_digitSum_entail_wit_2_3`, `p066_digitSum_return_wit_1`.
  - Fix: replaced all manual `Admitted.` bodies with real proofs. Prefix-sum helper facts are local assertions inside witness proofs; no top-level helper lemmas were added.

## Notes

- `qcp-mcp` / `rocq-mcp` tools were not exposed in this session. Annotation used scratch `linux-binary/symexec`; proof used subagent-owned serial scratch fallback with `coqc`.
- The default `vc-proving` script pipeline was not used because this runner prompt explicitly forbids reading `scripts/`.
- Cleanup removed the active case `.tmp` proof probes/backups and Coq `.aux` files. Sandbox-owned busy mount entries under `logs/.tmp` could not be removed by the process.
