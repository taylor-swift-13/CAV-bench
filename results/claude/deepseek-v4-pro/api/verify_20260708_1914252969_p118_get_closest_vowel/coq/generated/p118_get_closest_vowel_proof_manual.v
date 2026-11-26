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
From SimpleC.EE.CAV.verify_20260708_1914252969_p118_get_closest_vowel Require Import p118_get_closest_vowel_goal.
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
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  left.
  split; [reflexivity |].
  split.
  - intro Hvowel.
    destruct Hvowel as [Hv | [Hv | [Hv | [Hv | [Hv | [Hv | [Hv | [Hv | [Hv | Hv]]]]]]]]];
    subst;
    match goal with H : ?X <> ?X |- _ => exfalso; apply H; reflexivity end.
  - match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_2 : is_vowel_code_return_wit_2.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_3 : is_vowel_code_return_wit_3.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_4 : is_vowel_code_return_wit_4.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_5 : is_vowel_code_return_wit_5.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_6 : is_vowel_code_return_wit_6.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_7 : is_vowel_code_return_wit_7.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_8 : is_vowel_code_return_wit_8.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_9 : is_vowel_code_return_wit_9.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_10 : is_vowel_code_return_wit_10.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_is_vowel_code_return_wit_11 : is_vowel_code_return_wit_11.
Proof.
  pre_process.
  unfold derivable1, orp, andp, coq_prop, is_vowel, emp in *.
  right.
  split; [reflexivity |].
  split; [subst; intuition |].
  match goal with H : is_unit ?m |- is_unit ?m => exact H end.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_1 : p118_get_closest_vowel_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst; cancel.
  - split_pures.
    { dump_pre_spatial. lia. }
    { dump_pre_spatial. lia. }
    { unfold no_candidate_after. dump_pre_spatial. intros j Hj. lia. }
    { dump_pre_spatial. exact H5. }
    { dump_pre_spatial. exact H6. }
    { dump_pre_spatial. exact H7. }
    { dump_pre_spatial. exact H1. }
Qed.

Ltac solve_entail_loop_inv :=
  pre_process;
  split_pure_spatial;
  [ cancel
  | split_pures;
    [ dump_pre_spatial; lia
    | dump_pre_spatial; lia
    | unfold no_candidate_after, closest_vowel_candidate, is_consonant, is_alpha, is_vowel in *;
      dump_pre_spatial; intros j [Hlt1 Hlt2]; intro Hcand;
      destruct Hcand as [Hpos [Hleft [Hcur Hright]]];
      assert (j = i0 \/ j > i0) by lia;
      destruct H as [Hj | Hj];
      [ subst j; try (destruct Hleft as [Halpha Hnv]; apply Hnv; assumption);
        try (destruct Hright as [Halpha Hnv]; apply Hnv; assumption);
        try (apply Hcur; assumption)
      | destruct Hleft as [Halpha Hnv]; apply Hnv; assumption ]
    | dump_pre_spatial; assumption
    | dump_pre_spatial; assumption
    | dump_pre_spatial; assumption
    | dump_pre_spatial; assumption ] ].

Lemma proof_of_p118_get_closest_vowel_entail_wit_2_1 : p118_get_closest_vowel_entail_wit_2_1.
Proof. solve_entail_loop_inv. Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_2_2 : p118_get_closest_vowel_entail_wit_2_2.
Proof. solve_entail_loop_inv. Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_2_3 : p118_get_closest_vowel_entail_wit_2_3.
Proof. solve_entail_loop_inv. Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_1 : p118_get_closest_vowel_return_wit_1.
Proof. Admitted.

Lemma proof_of_p118_get_closest_vowel_return_wit_2 : p118_get_closest_vowel_return_wit_2.
Proof. Admitted.

Lemma proof_of_p118_get_closest_vowel_return_wit_3 : p118_get_closest_vowel_return_wit_3.
Proof. Admitted.
