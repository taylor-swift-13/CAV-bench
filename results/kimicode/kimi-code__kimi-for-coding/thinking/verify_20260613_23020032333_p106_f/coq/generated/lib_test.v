Set Warnings "-overriding-logical-loadpath".
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import p106_f.
Require Import p106_f_lib.
Local Open Scope Z_scope.

Lemma Zeven_iff_rem2_test (i : Z) :
  0 <= i -> Z.even i = true <-> Z.rem i 2 = 0.
Proof.
  intros Hi.
  rewrite Z.rem_mod_eq_0 by lia.
  apply Zeven_iff_mod2.
Qed.

Lemma f_elem_rem_odd_test (i : Z) :
  0 <= i -> Z.rem i 2 <> 0 -> f_elem i = triangular i.
Proof.
  intros Hi Hrem.
  destruct (Z.even i) eqn:Heven.
  - exfalso.
    apply Zeven_iff_rem2_test in Heven; try lia.
    Show.
    apply Hrem.
    Show.
    assumption.
  - apply f_elem_odd. assumption.
Qed.
