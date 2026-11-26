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
From SimpleC.EE.CAV.verify_20260618_18542525727_p118_get_closest_vowel Require Import p118_get_closest_vowel_goal.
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
  left.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_2 : is_vowel_code_return_wit_2.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_3 : is_vowel_code_return_wit_3.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_4 : is_vowel_code_return_wit_4.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_5 : is_vowel_code_return_wit_5.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_6 : is_vowel_code_return_wit_6.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_7 : is_vowel_code_return_wit_7.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_8 : is_vowel_code_return_wit_8.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_9 : is_vowel_code_return_wit_9.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_10 : is_vowel_code_return_wit_10.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_is_vowel_code_return_wit_11 : is_vowel_code_return_wit_11.
Proof.
  pre_process.
  right.
  entailer!.
  unfold is_vowel.
  firstorder.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_1 : p118_get_closest_vowel_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  entailer!.
  unfold no_candidate_after.
  intros j Hj.
  lia.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_2 : p118_get_closest_vowel_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  assert (Hzi : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hzl : Znth (i - 1) (l ++ 0 :: nil) 0 = Znth (i - 1) l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hzr : Znth (i + 1) (l ++ 0 :: nil) 0 = Znth (i + 1) l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Halpha_i : is_alpha (Znth i l 0)).
  { apply H15; lia. }
  assert (Halpha_l : is_alpha (Znth (i - 1) l 0)).
  { apply H15; lia. }
  assert (Halpha_r : is_alpha (Znth (i + 1) l 0)).
  { apply H15; lia. }
  assert (Hrng_i : 0 <= Znth i l 0 < 256).
  { destruct Halpha_i; lia. }
  assert (Hrng_l : 0 <= Znth (i - 1) l 0 < 256).
  { destruct Halpha_l; lia. }
  assert (Hrng_r : 0 <= Znth (i + 1) l 0 < 256).
  { destruct Halpha_r; lia. }
  unfold closest_vowel_candidate, is_consonant, is_alpha.
  rewrite Hzi, Hzl, Hzr in *.
  destruct Halpha_l as [Halpha_l | Halpha_l].
  destruct Halpha_i as [Halpha_i | Halpha_i].
  destruct Halpha_r as [Halpha_r | Halpha_r].
  repeat split; try lia; try tauto.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_3_1 : p118_get_closest_vowel_entail_wit_3_1.
Proof.
  pre_process.
  entailer!.
  unfold closest_vowel_candidate.
  intros [_ [_ [_ Hcand]]].
  unfold is_consonant in Hcand.
  tauto.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_3_2 : p118_get_closest_vowel_entail_wit_3_2.
Proof.
  pre_process.
  entailer!.
  unfold closest_vowel_candidate.
  intros [_ [_ [_ Hcand]]].
  unfold is_consonant in Hcand.
  tauto.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_3_3 : p118_get_closest_vowel_entail_wit_3_3.
Proof.
  pre_process.
  entailer!.
  unfold closest_vowel_candidate.
  intros [_ [_ Hvowel _]].
  contradiction.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_4 : p118_get_closest_vowel_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold no_candidate_after in *.
  intros j Hj.
  destruct (Z_lt_ge_dec j i) as [Hlt | Hge].
  - apply H15; lia.
  - assert (j = i) by lia.
    subst j.
    exact H14.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_5 : p118_get_closest_vowel_entail_wit_5.
Proof.
  pre_process.
  assert (i = 0) by lia.
  subst i.
  entailer!.
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_1 : p118_get_closest_vowel_return_wit_1.
Proof.
  pre_process.
  Exists nil.
  Exists 0.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out 1 (app nil (cons 0 nil))).
  - split_pures.
    + exact H2.
    + intros k Hk. lia.
    + reflexivity.
    + lia.
    + lia.
    + unfold problem_118_spec.
      right.
      split.
      * intros j Hj.
        unfold no_candidate_after in H4.
        apply H4; lia.
      * reflexivity.
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_2 : p118_get_closest_vowel_return_wit_2.
Proof.
  pre_process.
  Exists (cur :: nil).
  Exists 1.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out 2 (app (cur :: nil) (cons 0 nil))).
  - split_pures.
    + exact H17.
    + intros k Hk.
      assert (k = 0) by lia.
      subst k.
      specialize (H18 i).
      assert (0 <= i < len) by lia.
      specialize (H18 H).
      rewrite H5 in H18.
      exact H18.
    + reflexivity.
    + lia.
    + lia.
    + unfold problem_118_spec.
      left.
      exists i.
      repeat split; try assumption.
      rewrite H5.
      reflexivity.
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_3 : p118_get_closest_vowel_return_wit_3.
Proof.
  pre_process.
  Exists nil.
  Exists 0.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full retval 1 (app nil (cons 0 nil))).
  - split_pures.
    + exact H5.
    + intros k Hk. lia.
    + reflexivity.
    + lia.
    + lia.
    + unfold problem_118_spec.
      right.
      split.
      * intros j Hj.
        lia.
      * reflexivity.
Qed.
