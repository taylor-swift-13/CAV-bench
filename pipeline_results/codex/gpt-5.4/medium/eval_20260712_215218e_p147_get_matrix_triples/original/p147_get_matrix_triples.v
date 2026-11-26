Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Definition choose3_147 (x : Z) : Z :=
  x * (x - 1) * (x - 2) / 6.

Definition residue0_count_147 (n : Z) : Z :=
  (n + 1) / 3.

Definition residue1_count_147 (n : Z) : Z :=
  n - residue0_count_147 n.

Definition get_matrix_triples_147 (n : Z) : Z :=
  choose3_147 (residue0_count_147 n) +
  choose3_147 (residue1_count_147 n).
