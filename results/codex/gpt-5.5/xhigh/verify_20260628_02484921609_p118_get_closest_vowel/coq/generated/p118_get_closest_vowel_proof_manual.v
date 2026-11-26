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
From SimpleC.EE.CAV.verify_20260628_02484921609_p118_get_closest_vowel Require Import p118_get_closest_vowel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p118_get_closest_vowel.
Local Open Scope sac.

Lemma proof_of_is_vowel_code_return_wit_1 : is_vowel_code_return_wit_1.
Proof.
  pre_process.
  Left.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_2 : is_vowel_code_return_wit_2.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_3 : is_vowel_code_return_wit_3.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_4 : is_vowel_code_return_wit_4.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_5 : is_vowel_code_return_wit_5.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_6 : is_vowel_code_return_wit_6.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_7 : is_vowel_code_return_wit_7.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_8 : is_vowel_code_return_wit_8.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_9 : is_vowel_code_return_wit_9.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_10 : is_vowel_code_return_wit_10.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_11 : is_vowel_code_return_wit_11.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  + cancel.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. unfold is_vowel. tauto.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_1 : p118_get_closest_vowel_entail_wit_1.
Proof.
  pre_process.
  subst.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [dump_pre_spatial; unfold no_candidate_after; intros; lia].
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_2 : p118_get_closest_vowel_entail_wit_2.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [dump_pre_spatial; rewrite app_Znth1 by lia; reflexivity];
    try solve [
      dump_pre_spatial;
      rewrite app_Znth1 by lia;
      match goal with
      | Hrange: ascii_range l |- _ => apply Hrange; lia
      end
    ].
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_3 : p118_get_closest_vowel_entail_wit_3.
Proof.
  pre_process.
  subst.
  rewrite CharArray.undef_seg_empty.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [
      dump_pre_spatial;
      unfold is_consonant;
      split;
      [ match goal with
        | Halpha: alpha_range l |- _ => apply Halpha; lia
        end
      | assumption ]
    ];
    try solve [
      dump_pre_spatial;
      unfold closest_vowel_candidate;
      repeat split; try lia; try assumption;
      unfold is_consonant; split;
      [ match goal with
        | Halpha: alpha_range l |- _ => apply Halpha; lia
        end
      | assumption ]
    ];
    try solve [
      dump_pre_spatial;
      unfold problem_118_spec;
      left; exists i;
      repeat split; try assumption;
      unfold closest_vowel_candidate;
      repeat split; try lia; try assumption;
      unfold is_consonant; split;
      [ match goal with
        | Halpha: alpha_range l |- _ => apply Halpha; lia
        end
      | assumption ]
    ];
    try solve [
      dump_pre_spatial;
      match goal with
      | Hnz: forall k : Z, _ -> Znth k l 0 <> 0 |- Znth _ l 0 <> 0 =>
          apply Hnz; lia
      end
    ].
  + change (0 + 1 + 1) with (1 + 1).
    simpl.
    cancel.
  + dump_pre_spatial.
    unfold closest_vowel_candidate, is_consonant.
    repeat split; try lia; try assumption;
      match goal with
      | Halpha: alpha_range l |- is_alpha (Znth _ l 0) =>
          apply Halpha; lia
      end.
  + dump_pre_spatial.
    unfold problem_118_spec.
    left; exists i.
    repeat split; try assumption; try reflexivity.
    unfold closest_vowel_candidate, is_consonant.
    repeat split; try lia; try assumption;
      match goal with
      | Halpha: alpha_range l |- is_alpha (Znth _ l 0) =>
          apply Halpha; lia
      end.
  all: match goal with
       | Halpha: alpha_range ?xs |- is_alpha (Znth _ ?xs 0) =>
           apply Halpha; lia
       end.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_4_1 : p118_get_closest_vowel_entail_wit_4_1.
Proof.
  pre_process.
  subst.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [
      dump_pre_spatial;
      unfold closest_vowel_candidate, is_consonant; tauto
    ];
    try solve [
      dump_pre_spatial;
      unfold no_candidate_after in *;
      intros j Hj Hcand;
      assert (j = i \/ i < j) as [-> | Hgt] by lia;
      [ unfold closest_vowel_candidate, is_consonant in Hcand; tauto
      | match goal with
        | Hno: forall x : Z, _ -> ~ closest_vowel_candidate l x |- _ =>
            apply (Hno j); [lia | exact Hcand]
        end ]
    ].
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_4_2 : p118_get_closest_vowel_entail_wit_4_2.
Proof.
  pre_process.
  subst.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [
      dump_pre_spatial;
      unfold closest_vowel_candidate, is_consonant; tauto
    ];
    try solve [
      dump_pre_spatial;
      unfold no_candidate_after in *;
      intros j Hj Hcand;
      assert (j = i \/ i < j) as [-> | Hgt] by lia;
      [ unfold closest_vowel_candidate, is_consonant in Hcand; tauto
      | match goal with
        | Hno: forall x : Z, _ -> ~ closest_vowel_candidate l x |- _ =>
            apply (Hno j); [lia | exact Hcand]
        end ]
    ].
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_4_3 : p118_get_closest_vowel_entail_wit_4_3.
Proof.
  pre_process.
  subst.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [
      dump_pre_spatial;
      unfold closest_vowel_candidate, is_consonant; tauto
    ];
    try solve [
      dump_pre_spatial;
      unfold no_candidate_after in *;
      intros j Hj Hcand;
      assert (j = i \/ i < j) as [-> | Hgt] by lia;
      [ unfold closest_vowel_candidate, is_consonant in Hcand; tauto
      | match goal with
        | Hno: forall x : Z, _ -> ~ closest_vowel_candidate l x |- _ =>
            apply (Hno j); [lia | exact Hcand]
        end ]
    ].
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_6 : p118_get_closest_vowel_entail_wit_6.
Proof.
  pre_process.
  subst.
  rewrite CharArray.undef_seg_empty.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [
      dump_pre_spatial;
      unfold no_candidate_after in *;
      intros j Hj;
      match goal with
      | Hno: forall x : Z, _ -> ~ closest_vowel_candidate l x |- _ =>
          apply Hno; lia
      end
    ];
    try solve [
      dump_pre_spatial;
      unfold problem_118_spec;
      right; split; [ | reflexivity ];
      intros j Hj;
      unfold no_candidate_after in *;
      match goal with
      | Hno: forall x : Z, _ -> ~ closest_vowel_candidate l x |- _ =>
          apply Hno; lia
      end
    ].
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_1 : p118_get_closest_vowel_return_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) 0.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [dump_pre_spatial; intros k Hk; lia];
    try solve [dump_pre_spatial; rewrite Zlength_nil; reflexivity].
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_2 : p118_get_closest_vowel_return_wit_2.
Proof.
  pre_process.
  Exists (cur :: nil) 1.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [
      dump_pre_spatial;
      intros k Hk;
      assert (k = 0) by lia;
      subst k;
      rewrite Znth0_cons;
      assumption
    ];
    try solve [
      dump_pre_spatial;
      rewrite Zlength_cons, Zlength_nil;
      lia
    ].
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_3 : p118_get_closest_vowel_return_wit_3.
Proof.
  pre_process.
  subst.
  rewrite CharArray.undef_seg_empty.
  Exists (@nil Z) 0.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption];
    try solve [dump_pre_spatial; intros k Hk; lia];
    try solve [dump_pre_spatial; rewrite Zlength_nil; reflexivity];
    try solve [
      dump_pre_spatial;
      unfold problem_118_spec;
      right; split; [ | reflexivity ];
      intros j Hj Hcand;
      unfold closest_vowel_candidate in Hcand;
      lia
    ].
Qed.
