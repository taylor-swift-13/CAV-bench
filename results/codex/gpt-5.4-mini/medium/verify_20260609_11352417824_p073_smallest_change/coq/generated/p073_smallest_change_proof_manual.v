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
From SimpleC.EE.CAV.verify_20260609_11352417824_p073_smallest_change Require Import p073_smallest_change_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p073_smallest_change.
Local Open Scope sac.

Lemma proof_of_p073_smallest_change_safety_wit_9 : p073_smallest_change_safety_wit_9.
Proof.
  intros arr_size_pre arr_pre lv out i.
  Intros.
  subst out.
  assert (Hbound : forall n lv, 0 <= count_half_mismatches_upto_nat n lv <= Z.of_nat n).
  {
    clear H H0 H1 H2 H3 H4 H5 H6 arr_size_pre arr_pre i lv.
    induction n; intros; simpl.
    - nia.
    - destruct (Z.eqb (Znth (Z.of_nat n) lv 0) (Znth (Zlength lv - 1 - Z.of_nat n) lv 0)) eqn:E.
      + specialize (IHn lv). nia.
      + specialize (IHn lv). nia.
  }
  assert (Hcount_le : count_half_mismatches_upto i lv <= i).
  {
    unfold count_half_mismatches_upto.
    specialize (Hbound (Z.to_nat i) lv).
    rewrite Z2Nat.id in Hbound by lia.
    exact (proj2 Hbound).
  }
  assert (Hcount_nonneg : 0 <= count_half_mismatches_upto i lv) by
      (unfold count_half_mismatches_upto; specialize (Hbound (Z.to_nat i) lv); rewrite Z2Nat.id in Hbound by lia; exact (proj1 Hbound)).
  split.
  - apply Z.le_trans with (m := i + 1).
    + apply Z.add_le_mono_r. exact Hcount_le.
    + lia.
  - apply Z.le_trans with (m := 0).
    + lia.
    + apply Z.add_nonneg_nonneg.
      * exact Hcount_nonneg.
      * lia.
Qed.

Lemma proof_of_p073_smallest_change_safety_wit_12 : p073_smallest_change_safety_wit_12.
Proof.
  intros lv out i.
  Intros.
  intros out0 i0.
  entailer!.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof.
  intros arr_size_pre arr_pre lv.
  Intros.
  entailer!.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_1 : p073_smallest_change_entail_wit_2_1.
Proof.
  intros arr_size_pre arr_pre lv out i.
  Intros.
  repeat intro.
  subst out.
  entailer!.
  replace (i + 1) with (Z.succ i) by lia.
  unfold count_half_mismatches_upto.
  rewrite Z2Nat.inj_succ by lia.
  simpl.
  rewrite <- H5.
  repeat rewrite Z2Nat.id by lia.
  remember (Z.eqb (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)) as b eqn:Eb.
  destruct b.
  - symmetry in Eb. apply Z.eqb_eq in Eb. contradiction.
  - simpl. repeat split; try lia; try reflexivity; try assumption.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_2 : p073_smallest_change_entail_wit_2_2.
Proof.
  intros arr_size_pre arr_pre lv out i.
  Intros.
  repeat intro.
  subst out.
  entailer!.
  replace (i + 1) with (Z.succ i) by lia.
  unfold count_half_mismatches_upto.
  rewrite Z2Nat.inj_succ by lia.
  simpl.
  rewrite <- H5.
  repeat rewrite Z2Nat.id by lia.
  remember (Z.eqb (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)) as b eqn:Eb.
  destruct b.
  - simpl. repeat split; try lia; try reflexivity; try assumption.
  - symmetry in Eb. apply Z.eqb_neq in Eb. contradiction.
Qed.

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  intros arr_size_pre arr_pre lv out i.
  Intros.
  repeat intro.
  subst out.
  entailer!.
  assert (Hi : i = arr_size_pre / 2).
  {
    apply (Z.div_unique arr_size_pre 2 i (arr_size_pre - 2 * i)).
    - left. lia.
    - lia.
  }
  rewrite Hi.
  rewrite <- H5.
  reflexivity.
Qed.
