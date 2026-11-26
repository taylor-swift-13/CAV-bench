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
From SimpleC.EE.CAV.verify_20260720_194849v_p161_solve Require Import p161_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p161_solve.
Local Open Scope sac.

Lemma proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval_2.
    cancel (CharArray.undef_full retval (len0 + 1)).
    cancel (CharArray.full s_pre (len0 + 1) (s_chars ++ 0 :: nil)).
    cancel (&("n") # Int |-> len0).
  - split_pures; try lia.
    + intros Hfalse. exfalso. lia.
    + intros k Hk. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (s_chars ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len0 + 1)).
  - split_pures; try lia.
    + intros _. exact H12.
    + intros k Hk _. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (s_chars ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len0 + 1)).
  - split_pures; try lia.
    + intros _. apply H11. exists i. lia.
    + intros k Hk _. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (s_chars ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len0 + 1)).
  - split_pures; try lia.
    + exact H12.
    + intros k Hk Hletter.
      destruct (Z_lt_eq_dec k i).
      * apply H13; lia.
      * subst k. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (s_chars ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len0 + 1)).
  - split_pures; try lia.
    + exact H11.
    + intros k Hk Hletter.
      destruct (Z_lt_eq_dec k i).
      * apply H12; lia.
      * subst k. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (s_chars ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len0 + 1)).
  - split_pures; try lia.
    + exact H10.
    + intros k Hk Hletter.
      destruct (Z_lt_eq_dec k i).
      * apply H11; lia.
      * subst k. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (s_chars ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len0 + 1)).
  - split_pures; try lia.
    + assert (i = len0) by lia. subst i. exact H8.
    + intros k Hk Hletter. apply H9. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4 : p161_solve_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (s_chars ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len0 + 1)).
  - apply H6. exact H.
Qed.

Lemma proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Proof.
  pre_process.
  Exists 1.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.undef_seg out 0 (len0 + 1)).
  - split_pures; try lia.
    + rewrite Zlength_nil. reflexivity.
    + unfold SwapCaseString. split.
      * rewrite Zlength_nil. reflexivity.
      * intros k Hk. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_6_1 : p161_solve_entail_wit_6_1.
Proof.
  pre_process.
  Exists (app out_chars_2 (cons (signed_last_nbits (Znth i (app s_chars (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_chars_2 (cons (signed_last_nbits (Znth i (app s_chars (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len0 + 1)).
  - split_pures; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil, H11. lia.
    + unfold SwapCaseString in *.
      destruct H12 as [Hlen Hswap].
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i).
        -- rewrite Znth_app1 by (rewrite H11; lia).
           apply Hswap. lia.
        -- assert (k = i) by lia. subst k.
           rewrite Znth_app2 by (rewrite H11; lia).
           rewrite Z.sub_diag. simpl.
           unfold SwapCaseChar.
           right; left.
           split; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_6_2 : p161_solve_entail_wit_6_2.
Proof.
  pre_process.
  Exists (app out_chars_2 (cons (Znth i (app s_chars (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_chars_2 (cons (Znth i (app s_chars (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len0 + 1)).
  - split_pures; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil, H10. lia.
    + unfold SwapCaseString in *.
      destruct H11 as [Hlen Hswap].
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i).
        -- rewrite Znth_app1 by (rewrite H10; lia).
           apply Hswap. lia.
        -- assert (k = i) by lia. subst k.
           rewrite Znth_app2 by (rewrite H10; lia).
           rewrite Z.sub_diag. simpl.
           unfold SwapCaseChar.
           right; right.
           split.
           ++ intros Hletter. destruct Hletter as [[Hlo _] | [_ Hhi]]; lia.
           ++ reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_6_3 : p161_solve_entail_wit_6_3.
Proof.
  pre_process.
  Exists (app out_chars_2 (cons (signed_last_nbits (Znth i (app s_chars (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_chars_2 (cons (signed_last_nbits (Znth i (app s_chars (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len0 + 1)).
  - split_pures; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil, H10. lia.
    + unfold SwapCaseString in *.
      destruct H11 as [Hlen Hswap].
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i).
        -- rewrite Znth_app1 by (rewrite H10; lia).
           apply Hswap. lia.
        -- assert (k = i) by lia. subst k.
           rewrite Znth_app2 by (rewrite H10; lia).
           rewrite Z.sub_diag. simpl.
           unfold SwapCaseChar.
           right; right.
           split.
           ++ intros Hletter. destruct Hletter as [[Hlo _] | [Hlo _]]; lia.
           ++ rewrite signed_last_nbits_eq; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_6_4 : p161_solve_entail_wit_6_4.
Proof.
  pre_process.
  Exists (app out_chars_2 (cons (Znth i (app s_chars (cons 0 nil)) 0 - 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_chars_2 (cons (Znth i (app s_chars (cons 0 nil)) 0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len0 + 1)).
  - split_pures; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil, H11. lia.
    + unfold SwapCaseString in *.
      destruct H12 as [Hlen Hswap].
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i).
        -- rewrite Znth_app1 by (rewrite H11; lia).
           apply Hswap. lia.
        -- assert (k = i) by lia. subst k.
           rewrite Znth_app2 by (rewrite H11; lia).
           rewrite Z.sub_diag. simpl.
           unfold SwapCaseChar.
           right; left.
           split; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_6_5 : p161_solve_entail_wit_6_5.
Proof.
  pre_process.
  Exists (app out_chars_2 (cons (Znth i (app s_chars (cons 0 nil)) 0 + 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_chars_2 (cons (Znth i (app s_chars (cons 0 nil)) 0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len0 + 1)).
  - split_pures; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil, H10. lia.
    + unfold SwapCaseString in *.
      destruct H11 as [Hlen Hswap].
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i).
        -- rewrite Znth_app1 by (rewrite H10; lia).
           apply Hswap. lia.
        -- assert (k = i) by lia. subst k.
           rewrite Znth_app2 by (rewrite H10; lia).
           rewrite Z.sub_diag. simpl.
           unfold SwapCaseChar.
           left.
           split; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_7 : p161_solve_entail_wit_7.
Proof.
  pre_process.
  Exists out_chars_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out len0 out_chars_2).
    cancel (CharArray.undef_seg out len0 (len0 + 1)).
  - split_pures; try lia.
    + unfold SwapCaseString in H6.
      destruct H6 as [Hlen _]. rewrite Hlen. lia.
    + assert (i = len0) by lia. subst i.
      replace (sublist 0 len0 s_chars) with s_chars in H6.
      * exact H6.
      * rewrite sublist_0; [rewrite firstn_all2 |]; try lia.
        rewrite Zlength_correct. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_8 : p161_solve_entail_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_p161_solve_entail_wit_9 : p161_solve_entail_wit_9.
Proof.
  pre_process.
  Exists 0.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.undef_seg out 0 (len0 + 1)).
  - split_pures; try lia.
    + rewrite Zlength_nil. reflexivity.
    + intros k Hk. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_10 : p161_solve_entail_wit_10.
Proof.
  pre_process.
  Exists (app out_chars_2 (cons (Znth (len0 - 1 - i) (app s_chars (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_chars_2 (cons (Znth (len0 - 1 - i) (app s_chars (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len0 + 1)).
  - split_pures; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil, H8. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by (rewrite H8; lia).
        apply H9. lia.
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by (rewrite H8; lia).
        rewrite Z.sub_diag. simpl. reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_11 : p161_solve_entail_wit_11.
Proof.
  pre_process.
  Exists out_chars_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out len0 out_chars_2).
    cancel (CharArray.undef_seg out len0 (len0 + 1)).
  - split_pures; try lia.
    + unfold ReverseString. split.
      * rewrite H6. lia.
      * intros k Hk.
        assert (i = len0) by lia. subst i.
        apply H7. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_12_1 : p161_solve_entail_wit_12_1.
Proof.
  pre_process.
  Exists out_chars_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out len0 out_chars_2).
    cancel (CharArray.undef_seg out len0 (len0 + 1)).
  - exact (or_introl (conj H H0)).
Qed.

Lemma proof_of_p161_solve_entail_wit_12_2 : p161_solve_entail_wit_12_2.
Proof.
  pre_process.
  Exists out_chars_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out len0 out_chars_2).
    cancel (CharArray.undef_seg out len0 (len0 + 1)).
  - right. split; assumption.
Qed.

Lemma proof_of_p161_solve_entail_wit_13 : p161_solve_entail_wit_13.
Proof.
  pre_process.
  Exists 0.
  Exists len0.
  Exists out_chars_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out (len0 + 1) (app out_chars_2 (cons 0 nil))).
  - split_pures; try lia.
Qed.

Lemma proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Proof.
  pre_process.
  Exists out_chars_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len0 + 1) (app s_chars (cons 0 nil))).
    cancel (CharArray.full out (len0 + 1) (app out_chars_2 (cons 0 nil))).
  - exact H.
Qed.
