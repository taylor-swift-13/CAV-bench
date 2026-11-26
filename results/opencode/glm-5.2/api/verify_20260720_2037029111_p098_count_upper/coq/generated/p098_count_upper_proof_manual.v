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
From SimpleC.EE.CAV.verify_20260720_2037029111_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
Require Import SimpleC.EE.CAV.verify_20260720_2037029111_p098_count_upper.p098_count_upper_lib.
Local Open Scope sac.

(* Safety witnesses *)

Lemma proof_of_p098_count_upper_safety_wit_11 : p098_count_upper_safety_wit_11.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_13 : p098_count_upper_safety_wit_13.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_15 : p098_count_upper_safety_wit_15.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_17 : p098_count_upper_safety_wit_17.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_19 : p098_count_upper_safety_wit_19.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count_upper_even_upto i l <= i) by (apply count_upper_even_upto_bound; assumption).
    destruct Hbound as [Hlo Hhi]. lia.
Qed.

(* Entail witness 1: loop entry *)

Lemma proof_of_p098_count_upper_entail_wit_1 : p098_count_upper_entail_wit_1.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (&("n") # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. symmetry. apply count_upper_even_upto_zero.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

(* Entail witnesses 2_1 through 2_5: vowel cases *)

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply Znth_app_cons0; lia).
      rewrite Happ in H.
      assert (Huv : is_upper_vowel (Znth i l 0) = true) by (rewrite H; reflexivity).
      assert (Hev : is_even_index i = true) by (apply is_even_index_true_iff; assumption).
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite count_upper_even_upto_succ by assumption.
      rewrite Hev, Huv. simpl. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply Znth_app_cons0; lia).
      rewrite Happ in H.
      assert (Huv : is_upper_vowel (Znth i l 0) = true) by (rewrite H; reflexivity).
      assert (Hev : is_even_index i = true) by (apply is_even_index_true_iff; assumption).
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite count_upper_even_upto_succ by assumption.
      rewrite Hev, Huv. simpl. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply Znth_app_cons0; lia).
      rewrite Happ in H.
      assert (Huv : is_upper_vowel (Znth i l 0) = true) by (rewrite H; reflexivity).
      assert (Hev : is_even_index i = true) by (apply is_even_index_true_iff; assumption).
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite count_upper_even_upto_succ by assumption.
      rewrite Hev, Huv. simpl. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply Znth_app_cons0; lia).
      rewrite Happ in H.
      assert (Huv : is_upper_vowel (Znth i l 0) = true) by (rewrite H; reflexivity).
      assert (Hev : is_even_index i = true) by (apply is_even_index_true_iff; assumption).
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite count_upper_even_upto_succ by assumption.
      rewrite Hev, Huv. simpl. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply Znth_app_cons0; lia).
      rewrite Happ in H.
      assert (Huv : is_upper_vowel (Znth i l 0) = true) by (rewrite H; reflexivity).
      assert (Hev : is_even_index i = true) by (apply is_even_index_true_iff; assumption).
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite count_upper_even_upto_succ by assumption.
      rewrite Hev, Huv. simpl. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

(* Entail witness 2_6: even index, non-vowel *)

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply Znth_app_cons0; lia).
      assert (H85 : Znth i l 0 <> 85) by (rewrite <- Happ; assumption).
      assert (H79 : Znth i l 0 <> 79) by (rewrite <- Happ; assumption).
      assert (H73 : Znth i l 0 <> 73) by (rewrite <- Happ; assumption).
      assert (H69 : Znth i l 0 <> 69) by (rewrite <- Happ; assumption).
      assert (H65 : Znth i l 0 <> 65) by (rewrite <- Happ; assumption).
      assert (Huv : is_upper_vowel (Znth i l 0) = false) by (apply is_upper_vowel_false; auto).
      assert (Hev : is_even_index i = true) by (apply is_even_index_true_iff; assumption).
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite count_upper_even_upto_succ by assumption.
      rewrite Hev, Huv. simpl. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

(* Entail witness 2_7: odd index *)

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hev : is_even_index i = false).
      { unfold is_even_index. apply Z.eqb_neq. assumption. }
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite count_upper_even_upto_succ by assumption.
      rewrite Hev. simpl. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

(* Return witness 1: loop exit *)

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_98_spec.
      match goal with H : count = count_upper_even_upto i l |- _ =>
        assert (Hi : i = Zlength l) by lia;
        rewrite Hi in H;
        rewrite count_upper_even_upto_eq_from in H;
        exact H
      end.
Qed.
