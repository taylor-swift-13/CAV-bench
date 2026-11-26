# Issues

- Manual VC holes: `p071_triangle_area_proof_manual.v` contained generated `Admitted.` witnesses for integer overflow checks and return-contract checks. Resolved by proving each witness from `problem_71_pre_z`, `problem_71_spec_z`, `valid_triangle_71_z`, and `heron_radicand_71_z`.
- Proof script adjustment: one split diagnostic was discharged by `pre_process` before later tactics ran, causing `No such goal.` during an intermediate compile. Resolved by using semicolon tacticals for the repeated safety proofs.
- References read: `../skills/verify/SKILL.md`, QCP official skill files under `.agents/skills/`, required annotation/proof/final-check docs, active staged C file, and active read-only dependency `deps/p071_triangle_area.v`.

Final Result: Success
