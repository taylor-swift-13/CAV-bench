Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Local Open Scope Z_scope.
Lemma t (n_pre n i : Z) (PreH2 : 2 <= i) (PreH3 : i <= 46341) (PreH4 : n <= n_pre) (PreH5 : n_pre <= 2147483647) : i + 1 <= 46341.
Proof. lia. Qed.
