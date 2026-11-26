# Issues

## Annotation

- Initial symexec failed in `contains` with `Lack of assertions in some paths for the loop`.
- Added checked loop invariants for `contains` and the main `p058_common` loop.
- VC checking then found annotation-level gaps in return/bounds witnesses: missing pre-state bridges, size bounds, and non-null facts.
- Strengthened invariants with `x/n/a` bridges in `contains`, and `out/data` non-null plus `l1_size/l2_size` bounds and pre-state bridges in the main loop.

## Proof

- `goal_check` initially failed because manual witnesses were absent.
- A stale scratch `.vo` caused one proving round to see an old `contains_return_wit_1` shape; stale compiled artifacts were removed and proof was redone from current source.
- Final manual proof contains exactly nine witness lemmas and no helper lemmas, `Admitted`, `Axiom`, or forbidden top-level definitions.

## References Used

- Repo skill: `../skills/verify/SKILL.md`
- QCP skills/docs requested in the prompt, including annotation rules, spec quality checklist, VC proving tactics, and final-check workflow.
- Official examples searched for style: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/array_cases.c`.
