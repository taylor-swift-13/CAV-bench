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
From SimpleC.EE.CAV.verify_20260623_20220621118_p073_smallest_change Require Import p073_smallest_change_goal.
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
    unfold smallest_change_int_range in H4.
    assert (H2i : 2 * i < Zlength lv) by (rewrite <- H3; lia).
    destruct (H4 i H1 H2i) as [[_ _] [Ha Hb]].
    lia.
  - dump_pre_spatial.
    unfold smallest_change_int_range in H4.
    assert (H2i : 2 * i < Zlength lv) by (rewrite <- H3; lia).
    destruct (H4 i H1 H2i) as [[_ _] [Ha Hb]].
    lia.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      assert (Hrec : count_half_mismatches_upto (i + 1) lv =
          count_half_mismatches_upto i lv +
          (if Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0) then 0 else 1)).
      { unfold count_half_mismatches_upto.
        rewrite Z2Nat.inj_add by lia.
        rewrite Nat.add_1_r.
        cbn [count_half_mismatches_upto_nat].
        rewrite !Z2Nat.id by lia.
        reflexivity. }
      rewrite <- H3 in Hrec.
      rewrite Hrec. rewrite H5.
      destruct (Z.eqb (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)) eqn:Heq.
      * apply Z.eqb_eq in Heq. contradiction.
      * replace (if false then 0 else 1) with 1 by reflexivity.
        lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_2 : p073_smallest_change_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      assert (Hrec : count_half_mismatches_upto (i + 1) lv =
          count_half_mismatches_upto i lv +
          (if Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0) then 0 else 1)).
      { unfold count_half_mismatches_upto.
        rewrite Z2Nat.inj_add by lia.
        rewrite Nat.add_1_r.
        cbn [count_half_mismatches_upto_nat].
        rewrite !Z2Nat.id by lia.
        reflexivity. }
      rewrite <- H3 in Hrec.
      rewrite Hrec. rewrite H5.
      destruct (Z.eqb (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)) eqn:Heq.
      * replace (if true then 0 else 1) with 0 by reflexivity.
        lia.
      * apply Z.eqb_neq in Heq. contradiction.
Qed.

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    unfold problem_73_spec.
    rewrite <- H2.
    assert (Hi : i = arr_size_pre / 2).
    { assert (Hb : arr_size_pre - 1 <= 2 * i <= arr_size_pre) by lia.
      assert (Hr : 0 <= arr_size_pre - 2 * i <= 1) by lia.
      assert (Harr : arr_size_pre = 2 * i + (arr_size_pre - 2 * i)) by lia.
      rewrite Harr.
      replace (2 * i) with (i * 2) by lia.
      rewrite Z.div_add_l by discriminate.
      assert (0 <= arr_size_pre - i * 2 < 2) by lia.
      rewrite Z.div_small by lia.
      lia. }
    rewrite <- Hi.
    exact H4.
Qed.
