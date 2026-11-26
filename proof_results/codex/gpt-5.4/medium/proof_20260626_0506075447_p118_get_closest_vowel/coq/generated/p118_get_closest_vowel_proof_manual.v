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
From SimpleC.EE.CAV.proof_20260626_0506075447_p118_get_closest_vowel Require Import p118_get_closest_vowel_goal.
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
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_2 : is_vowel_code_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_3 : is_vowel_code_return_wit_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_4 : is_vowel_code_return_wit_4.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_5 : is_vowel_code_return_wit_5.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_6 : is_vowel_code_return_wit_6.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_7 : is_vowel_code_return_wit_7.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_8 : is_vowel_code_return_wit_8.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_9 : is_vowel_code_return_wit_9.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_10 : is_vowel_code_return_wit_10.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_is_vowel_code_return_wit_11 : is_vowel_code_return_wit_11.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold is_vowel; tauto.
Qed. 

Lemma proof_of_p118_get_closest_vowel_entail_wit_1 : p118_get_closest_vowel_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&( "n")) # Int |-> len)).
    cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold no_candidate_after.
    intros j Hj.
    lia.
Qed. 

Lemma proof_of_p118_get_closest_vowel_entail_wit_2 : p118_get_closest_vowel_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - assert (Hi : 0 <= i < Zlength l) by lia.
    assert (Hir : 0 <= i + 1 < Zlength l) by lia.
    assert (Hil : 0 <= i - 1 < Zlength l) by lia.
    assert (Hcur_eq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { rewrite app_Znth1; lia. }
    assert (Hright_eq : Znth (i + 1) (app l (cons 0 nil)) 0 = Znth (i + 1) l 0).
    { rewrite app_Znth1; lia. }
    assert (Hleft_eq : Znth (i - 1) (app l (cons 0 nil)) 0 = Znth (i - 1) l 0).
    { rewrite app_Znth1; lia. }
    repeat match goal with
           | |- _ |-- _ && _ => split_pures
           end.
    all: try (dump_pre_spatial; auto; lia).
    + dump_pre_spatial.
      unfold closest_vowel_candidate, is_consonant.
      repeat split; try lia.
      * specialize (H15 (i - 1) Hil). exact H15.
      * rewrite <- Hleft_eq. exact H1.
      * rewrite <- Hcur_eq. exact H7.
      * specialize (H15 (i + 1) Hir). exact H15.
      * rewrite <- Hright_eq. exact H4.
Qed. 

Lemma proof_of_p118_get_closest_vowel_entail_wit_3_1 : p118_get_closest_vowel_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold not; intro Hcand.
    unfold closest_vowel_candidate, is_consonant in Hcand.
    destruct Hcand as [_ [Hleft _]].
    destruct Hleft as [_ Hnot].
    match goal with
    | Hlv : is_vowel (Znth (i - 1) (app l (cons 0 nil)) 0) |- _ =>
        rewrite app_Znth1 in Hlv by lia;
        apply Hnot; exact Hlv
    end.
Qed. 

Lemma proof_of_p118_get_closest_vowel_entail_wit_3_2 : p118_get_closest_vowel_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold not; intro Hcand.
    unfold closest_vowel_candidate, is_consonant in Hcand.
    destruct Hcand as [_ [_ [_ Hright]]].
    destruct Hright as [_ Hnot].
    match goal with
    | Hrv : is_vowel (Znth (i + 1) (app l (cons 0 nil)) 0) |- _ =>
        rewrite app_Znth1 in Hrv by lia;
        apply Hnot; exact Hrv
    end.
Qed. 

Lemma proof_of_p118_get_closest_vowel_entail_wit_3_3 : p118_get_closest_vowel_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold not; intro Hcand.
    unfold closest_vowel_candidate in Hcand.
    destruct Hcand as [_ [_ [Hcur _]]].
    match goal with
    | Hnv : ~ is_vowel (Znth i (app l (cons 0 nil)) 0) |- _ =>
        rewrite app_Znth1 in Hnv by lia;
        apply Hnv; exact Hcur
    end.
Qed. 

Lemma proof_of_p118_get_closest_vowel_entail_wit_4 : p118_get_closest_vowel_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold no_candidate_after in *.
    intros j Hj.
    assert (Hcase : j = i \/ i < j) by lia.
    destruct Hcase as [-> | Hgt].
    + exact H7.
    + apply H8. lia.
Qed. 

Lemma proof_of_p118_get_closest_vowel_entail_wit_5 : p118_get_closest_vowel_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    assert (i = 0) by lia.
    subst i.
    exact H8.
Qed. 

Lemma proof_of_p118_get_closest_vowel_return_wit_1 : p118_get_closest_vowel_return_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists 0.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty retval 1).
    cancel (CharArray.full retval (0 + 1) (app nil (cons 0 nil))).
    cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel.
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk' : 0 <= k < Zlength l) by (rewrite H4; exact Hk).
      specialize (H7 k Hk').
      unfold is_alpha in H7.
      lia.
    + dump_pre_spatial.
      right. split.
      * intros j Hj.
        unfold no_candidate_after in H9.
        apply H9. lia.
      * reflexivity.
Qed. 

Lemma proof_of_p118_get_closest_vowel_return_wit_2 : p118_get_closest_vowel_return_wit_2.
Proof.
  pre_process.
  assert (Hi : 0 <= i < Zlength l) by lia.
  assert (Halpha : is_alpha cur).
  {
    specialize (H8 i Hi).
    rewrite <- H11 in H8.
    exact H8.
  }
  assert (Hcur_range : - (2 ^ (8 - 1)) <= cur < 2 ^ (8 - 1)).
  {
    unfold is_alpha in Halpha.
    lia.
  }
  Exists (cur :: nil).
  Exists 1.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty retval 2).
    rewrite (signed_last_nbits_eq cur 8) by lia.
    simpl.
    cancel (CharArray.full retval (1 + 1) (app (cur :: nil) (cons 0 nil))).
    cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel.
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk' : 0 <= k < Zlength l) by (rewrite H5; exact Hk).
      specialize (H8 k Hk').
      unfold is_alpha in H8.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k = 0) by lia.
      subst k.
      simpl.
      change (cur <> 0).
      unfold is_alpha in Halpha.
      intro Hzero.
      destruct Halpha as [[Hlo Hhi] | [Hlo Hhi]].
      * rewrite Hzero in Hlo. lia.
      * rewrite Hzero in Hlo. lia.
    + dump_pre_spatial.
      left.
      exists i.
      split.
      * exact H14.
      * split.
        { exact H15. }
        { rewrite H11. reflexivity. }
Qed. 

Lemma proof_of_p118_get_closest_vowel_return_wit_3 : p118_get_closest_vowel_return_wit_3.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists 0.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty retval 1).
    cancel (CharArray.full retval (0 + 1) (app nil (cons 0 nil))).
    cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel.
  - repeat match goal with
      | |- _ |-- _ && _ => split_pures
      end.
    all: try (dump_pre_spatial; auto; lia).
    + dump_pre_spatial. right. split.
      * intros j Hj. lia.
      * reflexivity.
Qed. 
