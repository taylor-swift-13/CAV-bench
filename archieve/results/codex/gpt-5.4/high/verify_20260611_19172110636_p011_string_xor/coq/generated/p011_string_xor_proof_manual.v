Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260611_19172110636_p011_string_xor Require Import p011_string_xor_goal.
Require Import SimpleC.EE.LLM_bench.Engineering.string.strcat_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_1_1 : p011_string_xor_entail_wit_1_1.
Proof.
  pre_process.
  subst retval_3.
  subst retval_2.
  destruct (Z_lt_dec nb na).
  - Right.
    Exists l.
    split_pure_spatial.
    cancel.
    cancel.
    split_pures.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. exact H12.
    * dump_pre_spatial. exact H13.
    * dump_pre_spatial. intros. lia.
  - Left.
    assert (na = nb) by lia.
    subst nb.
    assert (Hz2 : Zlength l2 = na) by lia.
    rewrite Hz2 in *.
    Exists l.
    split_pure_spatial.
    cancel.
    cancel.
    split_pures.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. exact H12.
    * dump_pre_spatial. exact H13.
    * dump_pre_spatial. intros. lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_1_2 : p011_string_xor_entail_wit_1_2.
Proof.
  pre_process.
  subst retval_3.
  subst retval_2.
  Left.
  Exists l.
  split_pure_spatial.
  cancel.
  cancel.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. exact H12.
  - dump_pre_spatial. exact H13.
  - dump_pre_spatial. intros. lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (app l1 (cons 0 nil))).
  Intros_p Hlen1_full.
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (app l2 (cons 0 nil))).
  Intros_p Hlen2_full.
  prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth i 48 out_l_2)).
  Intros_p Hlen.
  Left.
  Exists (replace_Znth i 48 out_l_2).
  split_pure_spatial.
  cancel.
  cancel.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial.
    assert (Hlen1 : Zlength l1 = na).
    { rewrite Zlength_app, Zlength_cons in Hlen1_full. simpl in Hlen1_full. lia. }
    assert (Hlen2 : Zlength l2 = nb).
    { rewrite Zlength_app, Zlength_cons in Hlen2_full. simpl in Hlen2_full. lia. }
    assert (Hlen_out : Zlength out_l_2 = na + 1).
    { rewrite <- (Zlength_replace_Znth out_l_2 i 48). exact Hlen. }
    assert (Heq_idx :
      Znth i (app l1 (cons 0 nil)) 0 = Znth i (app l2 (cons 0 nil)) 0) by assumption.
    assert (Heq_core : Znth i l1 0 = Znth i l2 0).
    {
      assert (Hi1 : 0 <= i < Zlength l1) by (rewrite Hlen1; lia).
      assert (Hi2 : 0 <= i < Zlength l2) by (rewrite Hlen2; lia).
      assert (Hl1 : Znth i l1 0 = Znth i (app l1 (cons 0 nil)) 0).
      { symmetry. apply app_Znth1. exact Hi1. }
      assert (Hl2 : Znth i l2 0 = Znth i (app l2 (cons 0 nil)) 0).
      { symmetry. apply app_Znth1. exact Hi2. }
      exact (eq_trans Hl1 (eq_trans Heq_idx (eq_sym Hl2))).
    }
    assert (Hinv :
      forall k_3 : Z,
        0 <= k_3 < i ->
        ((Znth k_3 l1 0 = Znth k_3 l2 0 /\ Znth k_3 out_l_2 0 = 48) \/
         (Znth k_3 l1 0 <> Znth k_3 l2 0 /\ Znth k_3 out_l_2 0 = 49))) by assumption.
    intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + left; split.
      * exact Heq_core.
      * rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
    + assert (Hki : k < i) by lia.
      rewrite Znth_replace_Znth_Diff by lia.
      apply Hinv; lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (app l1 (cons 0 nil))).
  Intros_p Hlen1_full.
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (app l2 (cons 0 nil))).
  Intros_p Hlen2_full.
  prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth i 48 out_l_2)).
  Intros_p Hlen.
  Right.
  Exists (replace_Znth i 48 out_l_2).
  split_pure_spatial.
  cancel.
  cancel.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial.
    assert (Hlen1 : Zlength l1 = na).
    { rewrite Zlength_app, Zlength_cons in Hlen1_full. simpl in Hlen1_full. lia. }
    assert (Hlen2 : Zlength l2 = nb).
    { rewrite Zlength_app, Zlength_cons in Hlen2_full. simpl in Hlen2_full. lia. }
    assert (Hlen_out : Zlength out_l_2 = nb + 1).
    { rewrite <- (Zlength_replace_Znth out_l_2 i 48). exact Hlen. }
    assert (Heq_idx :
      Znth i (app l1 (cons 0 nil)) 0 = Znth i (app l2 (cons 0 nil)) 0) by assumption.
    assert (Heq_core : Znth i l1 0 = Znth i l2 0).
    {
      assert (Hi1 : 0 <= i < Zlength l1) by (rewrite Hlen1; lia).
      assert (Hi2 : 0 <= i < Zlength l2) by (rewrite Hlen2; lia).
      assert (Hl1 : Znth i l1 0 = Znth i (app l1 (cons 0 nil)) 0).
      { symmetry. apply app_Znth1. exact Hi1. }
      assert (Hl2 : Znth i l2 0 = Znth i (app l2 (cons 0 nil)) 0).
      { symmetry. apply app_Znth1. exact Hi2. }
      exact (eq_trans Hl1 (eq_trans Heq_idx (eq_sym Hl2))).
    }
    assert (Hinv :
      forall k_3 : Z,
        0 <= k_3 < i ->
        ((Znth k_3 l1 0 = Znth k_3 l2 0 /\ Znth k_3 out_l_2 0 = 48) \/
         (Znth k_3 l1 0 <> Znth k_3 l2 0 /\ Znth k_3 out_l_2 0 = 49))) by assumption.
    intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + left; split.
      * exact Heq_core.
      * rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
    + assert (Hki : k < i) by lia.
      rewrite Znth_replace_Znth_Diff by lia.
      apply Hinv; lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_3 : p011_string_xor_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (app l1 (cons 0 nil))).
  Intros_p Hlen1_full.
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (app l2 (cons 0 nil))).
  Intros_p Hlen2_full.
  prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth i 49 out_l_2)).
  Intros_p Hlen.
  Left.
  Exists (replace_Znth i 49 out_l_2).
  split_pure_spatial.
  cancel.
  cancel.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial.
    assert (Hlen1 : Zlength l1 = na).
    { rewrite Zlength_app, Zlength_cons in Hlen1_full. simpl in Hlen1_full. lia. }
    assert (Hlen2 : Zlength l2 = nb).
    { rewrite Zlength_app, Zlength_cons in Hlen2_full. simpl in Hlen2_full. lia. }
    assert (Hlen_out : Zlength out_l_2 = na + 1).
    { rewrite <- (Zlength_replace_Znth out_l_2 i 49). exact Hlen. }
    assert (Hneq_idx :
      Znth i (app l1 (cons 0 nil)) 0 <> Znth i (app l2 (cons 0 nil)) 0) by assumption.
    assert (Hneq_core : Znth i l1 0 <> Znth i l2 0).
    {
      assert (Hi1 : 0 <= i < Zlength l1) by (rewrite Hlen1; lia).
      assert (Hi2 : 0 <= i < Zlength l2) by (rewrite Hlen2; lia).
      assert (Hl1 : Znth i l1 0 = Znth i (app l1 (cons 0 nil)) 0).
      { symmetry. apply app_Znth1. exact Hi1. }
      assert (Hl2 : Znth i l2 0 = Znth i (app l2 (cons 0 nil)) 0).
      { symmetry. apply app_Znth1. exact Hi2. }
      intro Heq_core.
      apply Hneq_idx.
      exact (eq_trans (eq_sym Hl1) (eq_trans Heq_core Hl2)).
    }
    assert (Hinv :
      forall k_3 : Z,
        0 <= k_3 < i ->
        ((Znth k_3 l1 0 = Znth k_3 l2 0 /\ Znth k_3 out_l_2 0 = 48) \/
         (Znth k_3 l1 0 <> Znth k_3 l2 0 /\ Znth k_3 out_l_2 0 = 49))) by assumption.
    intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + right; split.
      * exact Hneq_core.
      * rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
    + assert (Hki : k < i) by lia.
      rewrite Znth_replace_Znth_Diff by lia.
      apply Hinv; lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_4 : p011_string_xor_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (app l1 (cons 0 nil))).
  Intros_p Hlen1_full.
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (app l2 (cons 0 nil))).
  Intros_p Hlen2_full.
  prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth i 49 out_l_2)).
  Intros_p Hlen.
  Right.
  Exists (replace_Znth i 49 out_l_2).
  split_pure_spatial.
  cancel.
  cancel.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial.
    assert (Hlen1 : Zlength l1 = na).
    { rewrite Zlength_app, Zlength_cons in Hlen1_full. simpl in Hlen1_full. lia. }
    assert (Hlen2 : Zlength l2 = nb).
    { rewrite Zlength_app, Zlength_cons in Hlen2_full. simpl in Hlen2_full. lia. }
    assert (Hlen_out : Zlength out_l_2 = nb + 1).
    { rewrite <- (Zlength_replace_Znth out_l_2 i 49). exact Hlen. }
    assert (Hneq_idx :
      Znth i (app l1 (cons 0 nil)) 0 <> Znth i (app l2 (cons 0 nil)) 0) by assumption.
    assert (Hneq_core : Znth i l1 0 <> Znth i l2 0).
    {
      assert (Hi1 : 0 <= i < Zlength l1) by (rewrite Hlen1; lia).
      assert (Hi2 : 0 <= i < Zlength l2) by (rewrite Hlen2; lia).
      assert (Hl1 : Znth i l1 0 = Znth i (app l1 (cons 0 nil)) 0).
      { symmetry. apply app_Znth1. exact Hi1. }
      assert (Hl2 : Znth i l2 0 = Znth i (app l2 (cons 0 nil)) 0).
      { symmetry. apply app_Znth1. exact Hi2. }
      intro Heq_core.
      apply Hneq_idx.
      exact (eq_trans (eq_sym Hl1) (eq_trans Heq_core Hl2)).
    }
    assert (Hinv :
      forall k_3 : Z,
        0 <= k_3 < i ->
        ((Znth k_3 l1 0 = Znth k_3 l2 0 /\ Znth k_3 out_l_2 0 = 48) \/
         (Znth k_3 l1 0 <> Znth k_3 l2 0 /\ Znth k_3 out_l_2 0 = 49))) by assumption.
    intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + right; split.
      * exact Hneq_core.
      * rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
    + assert (Hki : k < i) by lia.
      rewrite Znth_replace_Znth_Diff by lia.
      apply Hinv; lia.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = nb) by lia.
  subst i.
  prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth nb 0 out_l_2)).
  Intros_p Hlen_out_full.
  Left.
  Exists (sublist 0 nb out_l_2).
  Exists nb.
  split_pure_spatial.
  - assert (Hlen_out : Zlength out_l_2 = nb + 1).
    { rewrite <- (Zlength_replace_Znth out_l_2 nb 0). exact Hlen_out_full. }
    assert (Hshape : replace_Znth nb 0 out_l_2 = sublist 0 nb out_l_2 ++ 0 :: nil).
    {
      assert (Hprefix_len : Zlength (sublist 0 nb out_l_2) = nb).
      { apply Zlength_sublist0. rewrite Hlen_out. lia. }
      rewrite <- (sublist_self out_l_2 (nb + 1)) at 1 by (symmetry; exact Hlen_out).
      rewrite helper_sublist_snoc_Z with (d := 0) by (rewrite Hlen_out; lia).
      rewrite replace_Znth_app_r by (rewrite Hprefix_len; lia).
      rewrite replace_Znth_nothing by lia.
      replace (nb - Zlength (sublist 0 nb out_l_2)) with 0 by (rewrite Hprefix_len; lia).
      simpl.
      reflexivity.
    }
    rewrite Hshape.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Znth_sublist0 by lia.
      specialize (H11 k Hk).
      destruct H11 as [[_ Hout] | [_ Hout]]; lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Znth_sublist0 by lia.
      apply H11; lia.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = na) by lia.
  subst i.
  prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth na 0 out_l_2)).
  Intros_p Hlen_out_full.
  Right.
  Exists (sublist 0 na out_l_2).
  Exists na.
  split_pure_spatial.
  - assert (Hlen_out : Zlength out_l_2 = na + 1).
    { rewrite <- (Zlength_replace_Znth out_l_2 na 0). exact Hlen_out_full. }
    assert (Hshape : replace_Znth na 0 out_l_2 = sublist 0 na out_l_2 ++ 0 :: nil).
    {
      assert (Hprefix_len : Zlength (sublist 0 na out_l_2) = na).
      { apply Zlength_sublist0. rewrite Hlen_out. lia. }
      rewrite <- (sublist_self out_l_2 (na + 1)) at 1 by (symmetry; exact Hlen_out).
      rewrite helper_sublist_snoc_Z with (d := 0) by (rewrite Hlen_out; lia).
      rewrite replace_Znth_app_r by (rewrite Hprefix_len; lia).
      rewrite replace_Znth_nothing by lia.
      replace (na - Zlength (sublist 0 na out_l_2)) with 0 by (rewrite Hprefix_len; lia).
      simpl.
      reflexivity.
    }
    rewrite Hshape.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Znth_sublist0 by lia.
      specialize (H11 k Hk).
      destruct H11 as [[_ Hout] | [_ Hout]]; lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Znth_sublist0 by lia.
      apply H11; lia.
Qed.
