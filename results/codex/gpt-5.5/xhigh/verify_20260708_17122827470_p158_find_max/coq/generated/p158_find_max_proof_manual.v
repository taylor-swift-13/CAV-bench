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
From SimpleC.EE.CAV.verify_20260708_17122827470_p158_find_max Require Import p158_find_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p158_find_max.
Local Open Scope sac.

Lemma proof_of_find_max_safety_wit_27 : find_max_safety_wit_27.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold count_scan_state_158 in PreH18.
    destruct PreH18 as [Hj [_ [_ Hunique]]].
    unfold rows_well_formed_158 in PreH5.
    destruct PreH5 as [_ Hrows].
    specialize (Hrows i ltac:(lia)).
    cbn in Hrows.
    destruct Hrows as [_ [_ [_ [Hprefix _]]]].
    specialize (Hprefix j Hj).
    rewrite Hunique.
    lia.
  - dump_pre_spatial.
    unfold count_scan_state_158 in PreH18.
    destruct PreH18 as [_ [_ [_ Hunique]]].
    rewrite Hunique.
    pose proof (Nat2Z.is_nonneg
      (count_unique_chars
        (string_of_list_z_158
          (firstn (Z.to_nat j) (row_payload_z_158 (Znth i rows nil)))))).
    lia.
Qed.

Lemma proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Proof.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; simpl.
    + unfold reset_prefix_state_158.
      repeat split; simpl; try lia.
    + reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + unfold reset_prefix_state_158 in *.
      destruct PreH15 as [Hk_range [Hlen Hz]].
      repeat split; try lia.
      intros c Hc.
      destruct (Z.eq_dec c k) as [Heq | Hneq].
      * subst. unfold zeros. rewrite Znth_repeat. reflexivity.
      * apply Hz. lia.
    + assert (Hlenz : Zlength (zeros 128) = 128).
      { unfold zeros. rewrite Zlength_correct, repeat_length. reflexivity. }
      destruct PreH15 as [Hk_range _].
      assert (Hzk : Znth k (zeros 128) 0 = 0).
      { unfold zeros. rewrite Znth_repeat. reflexivity. }
      rewrite (sublist_split 0 (k + 1) k (zeros 128)); try lia.
      rewrite (sublist_single 0 k (zeros 128)); try lia.
      rewrite Hzk.
      reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof.
  aggressive_pre_process.
  unfold reset_prefix_state_158 in PreH15.
  destruct PreH15 as [Hk_range [Hlen Hz]].
  assert (Hk : k = 128) by lia.
  subst k.
  assert (Hsub : sublist 0 128 (zeros 128) = zeros 128).
  { apply sublist_self. reflexivity. }
  rewrite Hsub.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_seg_empty (&( "seen" )) 128).
    cancel (IntArray.full &( "seen" ) 128 (zeros 128)).
    cancel emp.
  - split_pures; dump_pre_spatial.
    + unfold reset_prefix_state_158.
      repeat split; try assumption; try lia.
    + reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + unfold zeros. rewrite Zlength_correct, repeat_length. reflexivity.
    + unfold best_prefix_state_158.
      split.
      * pose proof (Zlength_nonneg rows). lia.
      * left. repeat split; lia.
Qed.

Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold reset_prefix_state_158.
    repeat split; try lia; try assumption.
Qed.

Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + unfold reset_prefix_state_158 in *.
      destruct PreH12 as [Hk_range [Hlen Hz]].
      repeat split; try rewrite Zlength_replace_Znth; try assumption; try lia.
      intros c Hc.
      destruct (Z.eq_dec c k) as [Heq | Hneq].
      * subst.
        rewrite Znth_replace_Znth_Same; try lia.
      * rewrite Znth_replace_Znth_Diff; try lia.
        apply Hz. lia.
    + rewrite Zlength_replace_Znth.
      assumption.
Qed.
