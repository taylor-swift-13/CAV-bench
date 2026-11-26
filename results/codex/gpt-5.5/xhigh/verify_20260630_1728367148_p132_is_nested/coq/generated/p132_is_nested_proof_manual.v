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
From SimpleC.EE.CAV.verify_20260630_1728367148_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - rewrite H.
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    match goal with Hstate : state = 0 |- _ => rewrite Hstate end.
    match goal with
    | Hlen : Zlength l = len, Hchr : Znth i (l ++ 0 :: nil) 0 = 91 |- _ =>
        rewrite app_Znth1 in Hchr by (rewrite Hlen; lia);
        rewrite Hchr
    end.
    unfold subseq_step.
    reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    match goal with Hstate : state = 0 |- _ => rewrite Hstate end.
    match goal with
    | Hlen : Zlength l = len, Hchr : Znth i (l ++ 0 :: nil) 0 <> 91 |- _ =>
        rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
    end.
    unfold subseq_step.
    destruct (Z.eqb (Znth i l 0) 91) eqn:Hchr_eq.
    + apply Z.eqb_eq in Hchr_eq; contradiction.
    + reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    match goal with Hstate : state = 1 |- _ => rewrite Hstate end.
    match goal with
    | Hlen : Zlength l = len, Hchr : Znth i (l ++ 0 :: nil) 0 = 91 |- _ =>
        rewrite app_Znth1 in Hchr by (rewrite Hlen; lia);
        rewrite Hchr
    end.
    unfold subseq_step.
    reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    match goal with Hstate : state = 1 |- _ => rewrite Hstate end.
    match goal with
    | Hlen : Zlength l = len, Hchr : Znth i (l ++ 0 :: nil) 0 <> 91 |- _ =>
        rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
    end.
    unfold subseq_step.
    destruct (Z.eqb (Znth i l 0) 91) eqn:Hchr_eq.
    + apply Z.eqb_eq in Hchr_eq; contradiction.
    + reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    match goal with Hstate : state = 2 |- _ => rewrite Hstate end.
    match goal with
    | Hlen : Zlength l = len, Hchr : Znth i (l ++ 0 :: nil) 0 = 93 |- _ =>
        rewrite app_Znth1 in Hchr by (rewrite Hlen; lia);
        rewrite Hchr
    end.
    unfold subseq_step.
    reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    match goal with Hstate : state = 2 |- _ => rewrite Hstate end.
    match goal with
    | Hlen : Zlength l = len, Hchr : Znth i (l ++ 0 :: nil) 0 <> 93 |- _ =>
        rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
    end.
    unfold subseq_step.
    destruct (Z.eqb (Znth i l 0) 93) eqn:Hchr_eq.
    + apply Z.eqb_eq in Hchr_eq; contradiction.
    + reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    match goal with Hstate : state = 3 |- _ => rewrite Hstate end.
    match goal with
    | Hlen : Zlength l = len, Hchr : Znth i (l ++ 0 :: nil) 0 = 93 |- _ =>
        rewrite app_Znth1 in Hchr by (rewrite Hlen; lia);
        rewrite Hchr
    end.
    unfold subseq_step.
    reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    match goal with Hstate : state = 3 |- _ => rewrite Hstate end.
    match goal with
    | Hlen : Zlength l = len, Hchr : Znth i (l ++ 0 :: nil) 0 <> 93 |- _ =>
        rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
    end.
    unfold subseq_step.
    destruct (Z.eqb (Znth i l 0) 93) eqn:Hchr_eq.
    + apply Z.eqb_eq in Hchr_eq; contradiction.
    + reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  assert (Hi_range : 0 <= i < Zlength l).
  { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
  assert (Hprefix_step :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    assert (Happend : forall st xs c,
      subseq_state_list st (xs ++ c :: nil) =
      subseq_step (subseq_state_list st xs) c).
    { intros st xs; revert st; induction xs as [| a xs IH]; intros st c; simpl; [reflexivity | apply IH]. }
    unfold subseq_state_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hlt : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hi_range; lia).
    pose proof (firstn_skipSn 0 (Z.to_nat i) l Hlt) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat by (rewrite length_firstn; lia).
    simpl.
    unfold Znth.
    apply Happend.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    rewrite Hprefix_step.
    match goal with Hpre : state = subseq_state_prefix i l |- _ => rewrite <- Hpre end.
    assert (Hstate4 : state = 4) by lia.
    rewrite Hstate4.
    unfold subseq_step.
    reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  assert (Hprefix_len : subseq_state_prefix i l = subseq_state_list 0 l).
  {
    unfold subseq_state_prefix.
    assert (Hi_len : i = Zlength l).
    { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
    rewrite Hi_len.
    rewrite firstn_all2.
    - reflexivity.
    - rewrite Zlength_correct.
      lia.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    unfold problem_132_spec, bool_of.
    simpl.
    split; intro Hspec.
    + discriminate Hspec.
    + exfalso.
      match goal with
      | Hneq : state <> 4, Hpre : state = subseq_state_prefix i l |- _ =>
          apply Hneq;
          rewrite Hpre;
          rewrite Hprefix_len;
          exact Hspec
      end.
Qed. 

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  assert (Hprefix_len : subseq_state_prefix i l = subseq_state_list 0 l).
  {
    unfold subseq_state_prefix.
    assert (Hi_len : i = Zlength l).
    { match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end. }
    rewrite Hi_len.
    rewrite firstn_all2.
    - reflexivity.
    - rewrite Zlength_correct.
      lia.
  }
  assert (Hstate_list4 : subseq_state_list 0 l = 4).
  {
    rewrite <- Hprefix_len.
    match goal with
    | Hstate : state = 4, Hpre : state = subseq_state_prefix i l |- _ =>
        rewrite <- Hpre;
        exact Hstate
    end.
  }
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; simpl; auto; lia].
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    unfold problem_132_spec, bool_of.
    simpl.
    split; intro Hspec.
    + exact Hstate_list4.
    + reflexivity.
Qed. 
