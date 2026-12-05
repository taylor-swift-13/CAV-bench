---
name: contract-review
description: Audit a frozen C/QCP entry-point contract against the task description and prepare Rocq evidence for human review.
---

# Scope

Use the task description and its examples to determine required behavior. Read the frozen C entry point, contract and definitions together. Reference implementations and tests may inform the review but cannot establish the requirement on their own.

Judge behavior the C interface can represent. Integer width, overflow guards, ordinary floating-point rounding and the absence of dynamic type tags do not by themselves establish a discrepancy. When the task leaves the input range open, an additional C safety precondition alone is insufficient.

# Findings

- **CORRECT**. The reviewer accepts the contract within the reviewed scope. No example, proof or coverage justification is required.
- **SPEC_MISMATCH**. On the disputed input and outcome, C agrees with the task and the contract rejects a required behavior or admits a forbidden one. Only a human-confirmed finding counts as a contract error.
- **SHARED_MISALIGNMENT**. C and the contract agree on the disputed behavior, and both depart from the task. Record this separately as a quality issue.

# Evidence for a discrepancy

Quote the deciding requirement and the frozen contract clause. Give the concrete input, disputed outcome and bindings. Quote the executable C fragment and trace its defined behavior on that input. Include caller-visible memory effects when relevant.

- `required_pair_rejected`: show that no valid binding satisfies Require for a required call, or that Ensure excludes the required behavior for an admitted call. Account for equivalent representations. Excluding one optional output is insufficient when the task allows several.
- `forbidden_pair_admitted`: exhibit a realizable initial state satisfying Require and a forbidden return value or final memory state satisfying Ensure for that call.

Supply a replayable Rocq theorem named `counterexample` using the frozen definitions and the actual meaning of each QCP clause. Use QCP spatial predicates for heap claims. Do not add axioms, admitted goals or assumptions that grant the conclusion. A human checks that the formal witness establishes the claimed discrepancy with the task.

# Report

Use the runner's JSON schema. For SPEC_MISMATCH use `suspected` and `code_contract=disagrees`; for SHARED_MISALIGNMENT use `quality_issue` and `code_contract=agrees`. Give the direction and set `scope=in_scope` for both.

If no witness remains, report `no_discrepancy_found` and leave evidence fields empty. Use `unresolved` only for an open question about a potentially in-scope witness. For either status set `mismatch=none`, explain the result briefly in `analysis`, and use `code_contract=unknown` when agreement is unsettled. The reviewer selects the final label.
