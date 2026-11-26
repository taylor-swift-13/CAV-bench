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
From SimpleC.EE.CAV.verify_20260611_215632v_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p061_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H1.
    cancel (CharArray.full brackets_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros k Hk.
      rewrite H1 in Hk.
      destruct (H2 k Hk) as [Hk40 | Hk41]; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_3 : p061_correct_bracketing_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H0. apply Zlength_nonneg.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst level.
      reflexivity.
    + dump_pre_spatial.
      intros j Hj.
      assert (j = 0) by lia.
      subst j.
      simpl.
      lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_4_1 : p061_correct_bracketing_entail_wit_4_1.
Proof.
  pre_process.
  assert (Hbal_app : forall xs ys, bracket_balance (xs ++ ys) = bracket_balance xs + bracket_balance ys).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Hneq40 : Znth i l 0 <> 40).
  {
    rewrite app_Znth1 in H1 by lia.
    exact H1.
  }
  assert (Hneq41 : Znth i l 0 <> 41).
  {
    rewrite app_Znth1 in H0 by lia.
    exact H0.
  }
  assert (Hnext_balance : level = bracket_balance (sublist 0 (i + 1) l)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by (rewrite <- H3; lia).
    rewrite Hbal_app.
    simpl.
    unfold bracket_delta.
    rewrite H8.
    destruct (Z.eqb_spec (Znth i l 0) 40); [contradiction|].
    destruct (Z.eqb_spec (Znth i l 0) 41); [contradiction|].
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hnext_balance.
    + dump_pre_spatial.
      intros j Hj.
      destruct (Z_le_gt_dec j i) as [Hji | Hji].
      * apply H9. lia.
      * assert (j = i + 1) by lia.
        subst j.
        rewrite <- Hnext_balance.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_4_2 : p061_correct_bracketing_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hbal_app : forall xs ys, bracket_balance (xs ++ ys) = bracket_balance xs + bracket_balance ys).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Heq41 : Znth i l 0 = 41).
  {
    rewrite app_Znth1 in H0 by lia.
    exact H0.
  }
  assert (Hnext_balance : level - 1 = bracket_balance (sublist 0 (i + 1) l)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by (rewrite <- H3; lia).
    rewrite Hbal_app.
    simpl.
    unfold bracket_delta.
    rewrite H8.
    rewrite Heq41.
    vm_compute.
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hnext_balance.
    + dump_pre_spatial.
      intros j Hj.
      destruct (Z_le_gt_dec j i) as [Hji | Hji].
      * apply H9. lia.
      * assert (j = i + 1) by lia.
        subst j.
        rewrite <- Hnext_balance.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_4_3 : p061_correct_bracketing_entail_wit_4_3.
Proof.
  pre_process.
  assert (Hbal_app : forall xs ys, bracket_balance (xs ++ ys) = bracket_balance xs + bracket_balance ys).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Heq40 : Znth i l 0 = 40).
  {
    rewrite app_Znth1 in H0 by lia.
    exact H0.
  }
  assert (Hnext_balance : level + 1 = bracket_balance (sublist 0 (i + 1) l)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by (rewrite <- H2; lia).
    rewrite Hbal_app.
    simpl.
    unfold bracket_delta.
    replace (bracket_balance (sublist 0 i l)) with level by lia.
    rewrite Heq40.
    rewrite Z.eqb_refl.
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hnext_balance.
    + dump_pre_spatial.
      intros j Hj.
      destruct (Z_le_gt_dec j i) as [Hji | Hji].
      * apply H8. lia.
      * assert (j = i + 1) by lia.
        subst j.
        rewrite <- Hnext_balance.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n_2) by lia.
  subst i.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold correct_bracketing, balanced_prefixes.
      split.
      * rewrite <- H2 in H7.
        unfold sublist in H7.
        simpl in H7.
        rewrite firstn_all2 in H7 by lia.
        lia.
      * intros j Hj.
        specialize (H8 j Hj).
        replace (firstn (Z.to_nat j) l) with (sublist 0 j l).
        exact H8.
        unfold sublist.
        simpl.
        reflexivity.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = n_2) by lia.
  subst i.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold not.
      intros Hcorr.
      unfold correct_bracketing in Hcorr.
      destruct Hcorr as [Hbal _].
      rewrite <- H2 in H7.
      unfold sublist in H7.
      simpl in H7.
      rewrite firstn_all2 in H7 by lia.
      lia.
Qed.
