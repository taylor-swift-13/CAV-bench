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
From SimpleC.EE.CAV.verify_20260620_1823575243_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p093_encode.
Local Open Scope sac.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  rewrite H1.
  rewrite (CharArray.seg_empty retval 0 0).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  entailer!.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by
    (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  rewrite app_Znth1 in H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11 by lia.
  Exists (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0) - 32) nil)).
  entailer!.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia.
      apply H23; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by (rewrite H18; lia).
      rewrite H18.
      replace (i - i) with 0 by lia.
      rewrite Znth0_cons.
      rewrite app_Znth1 by lia.
      lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia.
      apply H22; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by (rewrite H18; lia).
      rewrite H18.
      replace (i - i) with 0 by lia.
      rewrite Znth0_cons.
      rewrite app_Znth1 by lia.
      unfold encode_char, swap_case, is_vowel.
      replace (Z.leb 97 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
      replace (Z.leb (Znth i l 0) 122) with true by (symmetry; apply Z.leb_le; lia).
      simpl.
      repeat match goal with
      | |- context [Z.eqb ?a ?b] => replace (Z.eqb a b) with false by (symmetry; apply Z.eqb_neq; lia)
      end.
      reflexivity.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by
    (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  rewrite app_Znth1 in H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12 by lia.
  set (v := (Znth i (app l (cons 0 nil)) 0) + 32).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v.
    rewrite app_Znth1 by lia.
    symmetry.
    apply p093_encode_upper_nonvowel; lia. }
  assert (Hv_nonzero: v <> 0).
  { subst v. rewrite app_Znth1 by lia. lia. }
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by
    (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with
  | H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia
  end.
  match goal with
  | Hpre : problem_93_pre l |- _ =>
      pose proof (Hpre i ltac:(lia)) as Hpre_i;
      unfold is_upper, is_lower, is_space in Hpre_i;
      assert (Hx: Znth i l 0 = 32) by lia
  end.
  set (v := signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v.
    rewrite app_Znth1 by lia.
    rewrite Hx.
    rewrite signed_last_nbits_eq by lia.
    unfold encode_char, swap_case, is_vowel.
    vm_compute; reflexivity. }
  assert (Hv_nonzero: v <> 0).
  { subst v.
    rewrite app_Znth1 by lia.
    rewrite Hx.
    rewrite signed_last_nbits_eq by lia.
    lia. }
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by
    (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with
  | H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia
  end.
  match goal with
  | Hpre : problem_93_pre l |- _ =>
      pose proof (Hpre i ltac:(lia)) as Hpre_i;
      unfold is_upper, is_lower, is_space in Hpre_i;
      exfalso; lia
  end.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by
    (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with
  | H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia
  end.
  match goal with
  | Hpre : problem_93_pre l |- _ =>
      pose proof (Hpre i ltac:(lia)) as Hpre_i;
      unfold is_upper, is_lower, is_space in Hpre_i;
      exfalso; lia
  end.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) + 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_upper_vowel_shift; [lia|right;right;right;left;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) + 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_upper_vowel_shift; [lia|right;left;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) - 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_lower_vowel_shift; [lia|right;right;right;right;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) - 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_lower_vowel_shift; [lia|right;right;left;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) - 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_lower_vowel_shift; [lia|left;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) - 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_lower_vowel_shift; [lia|right;left;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) - 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_lower_vowel_shift; [lia|right;right;right;left;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) + 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_upper_vowel_shift; [lia|left;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) + 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_upper_vowel_shift; [lia|right;right;left;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  repeat match goal with H : context [Znth i (app l (cons 0 nil)) 0] |- _ => rewrite app_Znth1 in H by lia end.
  set (v := (Znth i (app l (cons 0 nil)) 0) + 32 + 2).
  assert (Hv: v = encode_char (Znth i l 0)).
  { subst v. rewrite app_Znth1 by lia. symmetry. apply p093_encode_upper_vowel_shift; [lia|right;right;right;right;lia]. }
  assert (Hv_nonzero: v <> 0) by (subst v; rewrite app_Znth1 by lia; lia).
  Exists (app out_l_2 (cons v nil)).
  entailer!.
  - eapply p093_extend_nonzero_prefix; eauto.
  - eapply p093_extend_encoded_prefix; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_3 : p093_encode_entail_wit_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength message_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hmsg_len.
  assert (HZlength_l: Zlength l = len) by
    (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hmsg_len; lia).
  assert (Hi_len: i = len) by lia.
  rewrite Hi_len in *.
  Exists out_l_2.
  entailer!.
  - eapply p093_exit_spec_from_prefix; eauto; lia.
Qed. 
