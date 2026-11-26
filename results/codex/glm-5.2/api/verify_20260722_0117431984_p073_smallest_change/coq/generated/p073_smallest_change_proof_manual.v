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
From SimpleC.EE.CAV.verify_20260722_0117431984_p073_smallest_change Require Import p073_smallest_change_goal.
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
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlt : 2 * i < Zlength lv) by lia.
    destruct (H7 i H4 Hlt) as [[_ _] [Hlo Hhi]].
    rewrite <- H6 in Hhi.
    exact Hhi.
  - dump_pre_spatial.
    assert (Hlt : 2 * i < Zlength lv) by lia.
    destruct (H7 i H4 Hlt) as [[_ _] [Hlo Hhi]].
    rewrite <- H6 in Hlo.
    exact Hlo.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_1 : p073_smallest_change_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold count_half_mismatches_upto.
      change (i + 1) with (Z.succ i).
      rewrite Z2Nat.inj_succ by exact H4.
      simpl.
      rewrite Z2Nat.id by exact H4.
      rewrite <- H3.
      rewrite (proj2 (Z.eqb_neq _ _) H).
      simpl.
      fold (count_half_mismatches_upto i lv).
      rewrite <- H6.
      lia.
    + dump_pre_spatial. exact H7.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold count_half_mismatches_upto.
      change (i + 1) with (Z.succ i).
      rewrite Z2Nat.inj_succ by exact H4.
      simpl.
      rewrite Z2Nat.id by exact H4.
      rewrite <- H3.
      assert (Heq : Z.eqb (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0) = true).
      { rewrite H. apply Z.eqb_refl. }
      rewrite Heq.
      simpl.
      fold (count_half_mismatches_upto i lv).
      rewrite <- H6.
      lia.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    unfold problem_73_spec.
    rewrite H5.
    f_equal.
    assert (Hmod_bound : 0 <= Zlength lv mod 2 < 2) by (apply Z.mod_pos_bound; lia).
    assert (Hdiv : Zlength lv = 2 * (Zlength lv / 2) + Zlength lv mod 2) by (apply Z.div_mod; lia).
    destruct (Z.eq_dec (Zlength lv mod 2) 0) as [Hz | Hnz].
    + rewrite Hz in Hdiv.
      assert (Hiq : i + i = 2 * (Zlength lv / 2)) by lia.
      lia.
    + assert (Hm1 : Zlength lv mod 2 = 1) by lia.
      rewrite Hm1 in Hdiv.
      assert (Hiq : i + i = 2 * (Zlength lv / 2)) by lia.
      lia.
Qed.
