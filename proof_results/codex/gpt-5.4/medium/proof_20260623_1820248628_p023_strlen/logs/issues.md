## Issues

- `p023_strlen_proof_manual.v` initially contained two `Admitted` obligations: `proof_of_p023_strlen_entail_wit_2` and `proof_of_p023_strlen_return_wit_1`.
  Resolution: proved the loop-step obligation by showing `Znth i (l ++ 0 :: nil) 0 <> 0` implies `i < n`, and proved the return obligation by showing `Znth i (l ++ 0 :: nil) 0 = 0` together with `problem_23_pre l` implies `i = n`.

- A transient compile failure occurred when `p023_strlen_proof_auto.v` was compiled in parallel with `p023_strlen_goal.v`.
  Error: `Cannot find a physical path bound to logical path p023_strlen_goal with prefix SimpleC.EE.CAV.proof_20260623_1820248628_p023_strlen.`
  Resolution: reran the required Coq compilation sequence sequentially in the prescribed order; the case compiled successfully.
