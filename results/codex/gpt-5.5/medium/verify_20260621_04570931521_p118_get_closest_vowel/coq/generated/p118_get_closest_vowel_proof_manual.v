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
From SimpleC.EE.CAV.verify_20260621_04570931521_p118_get_closest_vowel Require Import p118_get_closest_vowel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p118_get_closest_vowel.
Local Open Scope sac.

Lemma proof_of_is_vowel_code_return_wit_1 : is_vowel_code_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_2 : is_vowel_code_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_3 : is_vowel_code_return_wit_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_4 : is_vowel_code_return_wit_4.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_5 : is_vowel_code_return_wit_5.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_6 : is_vowel_code_return_wit_6.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_7 : is_vowel_code_return_wit_7.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_8 : is_vowel_code_return_wit_8.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_9 : is_vowel_code_return_wit_9.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_10 : is_vowel_code_return_wit_10.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_11 : is_vowel_code_return_wit_11.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_1 : p118_get_closest_vowel_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption;
      try (intros j Hj HC; unfold closest_vowel_candidate in HC; lia);
      try (right; split;
           [ intros j Hj HC; unfold closest_vowel_candidate in HC; lia
           | reflexivity ]).
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_2 : p118_get_closest_vowel_entail_wit_2.
Proof.
  pre_process.
  subst cur right left cur_vowel right_vowel left_vowel.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
    change (0 + 1) with 1.
    change (nil ++ 0 :: nil) with (0 :: nil).
    rewrite (CharArray.undef_seg_empty retval 1).
    cancel (CharArray.full retval 1 (0 :: nil)).
    cancel emp.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_3 : p118_get_closest_vowel_entail_wit_3.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption;
      try (unfold no_candidate_after; intros j Hj HC; lia).
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_4 : p118_get_closest_vowel_entail_wit_4.
Proof.
  pre_process.
  repeat match goal with
  | Hlen : Zlength l = len, H : context [Znth ?idx (l ++ 0 :: nil) 0] |- _ =>
      rewrite app_Znth1 in H by (rewrite Hlen; lia)
  end.
  assert (HCand : closest_vowel_candidate l i).
  {
    unfold closest_vowel_candidate, is_consonant.
    repeat split; try lia; try assumption;
      match goal with H : alpha_range l |- _ => apply H; lia end.
  }
  assert (HSpec : problem_118_spec l (Znth i l 0 :: nil)).
  {
    left.
    exists i.
    split.
    - exact HCand.
    - split; [assumption | reflexivity].
  }
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial;
      repeat match goal with
      | Hlen : Zlength l = len |- context [Znth ?idx (l ++ 0 :: nil) 0] =>
          rewrite app_Znth1 by (rewrite Hlen; lia)
      | Hlen : Zlength l = len, H : context [Znth ?idx (l ++ 0 :: nil) 0] |- _ =>
          rewrite app_Znth1 in H by (rewrite Hlen; lia)
      end;
      try lia; try assumption;
      try (match goal with
           | H : string_bridge.ascii_range l |- context [Znth ?idx l 0] =>
               pose proof (H idx ltac:(lia)); lia
           end);
      try (unfold is_consonant; split;
           [ match goal with H : alpha_range l |- _ => apply H; lia end
           | assumption ]);
      try (unfold closest_vowel_candidate; repeat split; try lia; try assumption;
           unfold is_consonant; split;
           [ match goal with H : alpha_range l |- _ => apply H; lia end
           | assumption ]);
      try (left; exists i; repeat split; try assumption; reflexivity).
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_5 : p118_get_closest_vowel_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
    change ((0 + 1) + 1) with 2.
    change ((nil ++ cur :: nil) ++ 0 :: nil) with (cur :: 0 :: nil).
    change ((cur :: nil) ++ 0 :: nil) with (cur :: 0 :: nil).
    rewrite (CharArray.undef_seg_empty retval 2).
    cancel (CharArray.full retval 2 (cur :: 0 :: nil)).
    cancel emp.
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption;
      try (intros k Hk; assert (k = 0) by lia; subst k; simpl;
           match goal with
           | Hcur : cur = Znth i l 0,
             Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
               rewrite Hcur; apply Hnz; lia
           end).
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_6_1 : p118_get_closest_vowel_entail_wit_6_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial;
      repeat match goal with
      | Hlen : Zlength l = len |- context [Znth ?idx (l ++ 0 :: nil) 0] =>
          rewrite app_Znth1 by (rewrite Hlen; lia)
      | Hlen : Zlength l = len, H : context [Znth ?idx (l ++ 0 :: nil) 0] |- _ =>
          rewrite app_Znth1 in H by (rewrite Hlen; lia)
      end;
      try lia; try assumption;
      try (match goal with
           | H : string_bridge.ascii_range l |- context [Znth ?idx l 0] =>
               pose proof (H idx ltac:(lia)); lia
           end);
      try (unfold closest_vowel_candidate; intros HC; destruct HC as [_ [[_ Hnot] _]]; contradiction);
      try (unfold no_candidate_after; intros j Hj;
           destruct (Z.eq_dec j i) as [Heq | Hneq];
           [ subst j; unfold closest_vowel_candidate; intros HC; destruct HC as [_ [[_ Hnot] _]]; contradiction
           | match goal with H : no_candidate_after i l |- _ => apply H; lia end ]).
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_6_2 : p118_get_closest_vowel_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial;
      repeat match goal with
      | Hlen : Zlength l = len |- context [Znth ?idx (l ++ 0 :: nil) 0] =>
          rewrite app_Znth1 by (rewrite Hlen; lia)
      | Hlen : Zlength l = len, H : context [Znth ?idx (l ++ 0 :: nil) 0] |- _ =>
          rewrite app_Znth1 in H by (rewrite Hlen; lia)
      end;
      try lia; try assumption;
      try (match goal with
           | H : string_bridge.ascii_range l |- context [Znth ?idx l 0] =>
               pose proof (H idx ltac:(lia)); lia
           end);
      try (unfold closest_vowel_candidate; intros HC; destruct HC as [_ [_ [_ [_ Hnot]]]]; contradiction);
      try (unfold no_candidate_after; intros j Hj;
           destruct (Z.eq_dec j i) as [Heq | Hneq];
           [ subst j; unfold closest_vowel_candidate; intros HC; destruct HC as [_ [_ [_ [_ Hnot]]]]; contradiction
           | match goal with H : no_candidate_after i l |- _ => apply H; lia end ]).
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_6_3 : p118_get_closest_vowel_entail_wit_6_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial;
      repeat match goal with
      | Hlen : Zlength l = len |- context [Znth ?idx (l ++ 0 :: nil) 0] =>
          rewrite app_Znth1 by (rewrite Hlen; lia)
      | Hlen : Zlength l = len, H : context [Znth ?idx (l ++ 0 :: nil) 0] |- _ =>
          rewrite app_Znth1 in H by (rewrite Hlen; lia)
      end;
      try lia; try assumption;
      try (match goal with
           | H : string_bridge.ascii_range l |- context [Znth ?idx l 0] =>
               pose proof (H idx ltac:(lia)); lia
           end);
      try (unfold closest_vowel_candidate; intros HC; destruct HC as [_ [_ [Hv _]]]; contradiction);
      try (unfold no_candidate_after; intros j Hj;
           destruct (Z.eq_dec j i) as [Heq | Hneq];
           [ subst j; unfold closest_vowel_candidate; intros HC; destruct HC as [_ [_ [Hv _]]]; contradiction
           | match goal with H : no_candidate_after i l |- _ => apply H; lia end ]).
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_8 : p118_get_closest_vowel_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption;
      try (intros j Hj; match goal with H : no_candidate_after i l |- _ => apply H; lia end);
      try (right; split;
           [ intros j Hj; match goal with H : no_candidate_after i l |- _ => apply H; lia end
           | reflexivity ]).
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_9 : p118_get_closest_vowel_entail_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
    change (0 + 1) with 1.
    change (nil ++ 0 :: nil) with (0 :: nil).
    rewrite (CharArray.undef_seg_empty retval 1).
    cancel (CharArray.full retval 1 (0 :: nil)).
    cancel emp.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_1 : p118_get_closest_vowel_return_wit_1.
Proof.
  pre_process.
  Exists nil 0.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
    change (0 + 1) with 1.
    change (nil ++ 0 :: nil) with (0 :: nil).
    cancel (CharArray.full out 1 (0 :: nil)).
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption;
      try (intros k Hk; lia);
      try (rewrite Zlength_nil; lia).
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_2 : p118_get_closest_vowel_return_wit_2.
Proof.
  pre_process.
  Exists (cur :: nil) 1.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
    change (1 + 1) with 2.
    change ((cur :: nil) ++ 0 :: nil) with (cur :: 0 :: nil).
    cancel (CharArray.full out 2 (cur :: 0 :: nil)).
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption;
      try (rewrite Zlength_cons; rewrite Zlength_nil; lia).
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_3 : p118_get_closest_vowel_return_wit_3.
Proof.
  pre_process.
  Exists nil 0.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (l ++ 0 :: nil)).
    change (0 + 1) with 1.
    change (nil ++ 0 :: nil) with (0 :: nil).
    cancel (CharArray.full out 1 (0 :: nil)).
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption;
      try (intros k Hk; lia);
      try (rewrite Zlength_nil; lia).
Qed.
