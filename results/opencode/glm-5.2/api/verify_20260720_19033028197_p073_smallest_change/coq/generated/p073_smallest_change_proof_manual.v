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
From SimpleC.EE.CAV.verify_20260720_19033028197_p073_smallest_change Require Import p073_smallest_change_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p073_smallest_change.
Local Open Scope sac.

Lemma count_half_mismatches_upto_succ :
  forall i lv, 0 <= i ->
    count_half_mismatches_upto (i + 1) lv =
    count_half_mismatches_upto i lv +
    (if Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0) then 0 else 1).
Proof.
  intros i lv Hi.
  unfold count_half_mismatches_upto.
  rewrite Z2Nat.inj_add by lia.
  replace (Z.to_nat 1) with 1%nat by reflexivity.
  rewrite Nat.add_1_r.
  simpl.
  rewrite (Z2Nat.id i Hi).
  reflexivity.
Qed.

Lemma proof_of_p073_smallest_change_safety_wit_9 : p073_smallest_change_safety_wit_9.
Proof.
  pre_process.
  unfold smallest_change_int_range in *.
  specialize (H5 i H6).
  assert (H2i : 2 * i < Zlength lv) by lia.
  specialize (H5 H2i) as [Hb1 Hb2].
  split_pures.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_1 : p073_smallest_change_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite (count_half_mismatches_upto_succ i lv H6).
      rewrite H3 in H.
      destruct (Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0)) eqn:Hb.
      * apply Z.eqb_eq in Hb. contradiction.
      * simpl. lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_2 : p073_smallest_change_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite (count_half_mismatches_upto_succ i lv H6).
      rewrite H3 in H.
      destruct (Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0)) eqn:Hb.
      * simpl. lia.
      * apply Z.eqb_neq in Hb. contradiction.
Qed.

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    unfold problem_73_spec.
    assert (Hq : Zlength lv = 2 * (Zlength lv / 2) + Zlength lv mod 2) by (apply Z.div_mod; lia).
    assert (Hr : 0 <= Zlength lv mod 2 < 2) by (apply Z.mod_bound_pos; lia).
    assert (Hi : i = Zlength lv / 2) by lia.
    subst i.
    assumption.
Qed.
