Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260706_0140181035_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260706_0140181035_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260706_0140181035_p013_greatest_common_divisor.p013_greatest_common_divisor_local_spec.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite <- PreH3.
    exact (Z.gcd_rem b a ltac:(lia)).
  - pose proof Z.rem_bound_pos b a ltac:(lia).
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite <- PreH3.
    replace (Zgcd b (Z.rem a b)) with (Zgcd (Z.rem a b) b) by apply Z.gcd_comm.
    replace (Zgcd a b) with (Zgcd b a) by apply Z.gcd_comm.
    exact (Z.gcd_rem a b ltac:(lia)).
  - pose proof Z.rem_bound_pos a b ltac:(lia).
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hdiv_ba : (a | b)%Z).
  {
    destruct (Z.rem_divide b a ltac:(lia)) as [Hmod _].
    exact (Hmod PreH1).
  }
  assert (Hgcd_ab : Zgcd a b = a).
  {
    apply Z.gcd_unique.
    - lia.
    - apply Z.divide_refl.
    - exact Hdiv_ba.
    - intros q Hqa _.
      exact Hqa.
  }
  assert (Hgcd : Zgcd a_pre b_pre = a).
  {
    rewrite <- PreH3.
    exact Hgcd_ab.
  }
  repeat split.
  - destruct (Z.mod_divide a_pre a ltac:(lia)) as [_ Hdiv].
    apply Hdiv.
    rewrite <- Hgcd.
    apply Z.gcd_divide_l.
  - destruct (Z.mod_divide b_pre a ltac:(lia)) as [_ Hdiv].
    apply Hdiv.
    rewrite <- Hgcd.
    apply Z.gcd_divide_r.
  - intros x Hx1 Hx2 Hxpos.
    destruct (Z.mod_divide a_pre x ltac:(lia)) as [Hdivx_a _].
    destruct (Z.mod_divide b_pre x ltac:(lia)) as [Hdivx_b _].
    pose proof Z.gcd_greatest a_pre b_pre x (Hdivx_a Hx1) (Hdivx_b Hx2) as Hxg.
    rewrite Hgcd in Hxg.
    apply Z.divide_pos_le.
    + lia.
    + exact Hxg.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hdiv_ab : (b | a)%Z).
  {
    destruct (Z.rem_divide a b ltac:(lia)) as [Hmod _].
    exact (Hmod PreH1).
  }
  assert (Hgcd_ab : Zgcd a b = b).
  {
    apply Z.gcd_unique.
    - lia.
    - exact Hdiv_ab.
    - apply Z.divide_refl.
    - intros q _ Hqb.
      exact Hqb.
  }
  assert (Hgcd : Zgcd a_pre b_pre = b).
  {
    rewrite <- PreH3.
    exact Hgcd_ab.
  }
  repeat split.
  - destruct (Z.mod_divide a_pre b ltac:(lia)) as [_ Hdiv].
    apply Hdiv.
    rewrite <- Hgcd.
    apply Z.gcd_divide_l.
  - destruct (Z.mod_divide b_pre b ltac:(lia)) as [_ Hdiv].
    apply Hdiv.
    rewrite <- Hgcd.
    apply Z.gcd_divide_r.
  - intros x Hx1 Hx2 Hxpos.
    destruct (Z.mod_divide a_pre x ltac:(lia)) as [Hdivx_a _].
    destruct (Z.mod_divide b_pre x ltac:(lia)) as [Hdivx_b _].
    pose proof Z.gcd_greatest a_pre b_pre x (Hdivx_a Hx1) (Hdivx_b Hx2) as Hxg.
    rewrite Hgcd in Hxg.
    apply Z.divide_pos_le.
    + lia.
    + exact Hxg.
Qed.
