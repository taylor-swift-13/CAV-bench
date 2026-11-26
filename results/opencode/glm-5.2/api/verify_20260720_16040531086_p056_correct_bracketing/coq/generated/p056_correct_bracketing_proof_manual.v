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
From SimpleC.EE.CAV.verify_20260720_16040531086_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  try subst retval.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
    apply derivable1_refl.
  - split_pures.
    all: try dump_pre_spatial.
    all: try lia.
    all: try assumption.
    all: try (unfold angle_level_upto, angle_level_upto_nat; simpl; reflexivity).
    all: try (unfold angle_nonnegative_prefix; intros k Hk; lia).
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - assert (Hfalse : False).
    { assert (Hzi : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
      { apply app_Znth1. lia. }
      assert (Hpre_elem : Znth i l 0 = 60 \/ Znth i l 0 = 62).
      { unfold problem_56_pre in H12.
        unfold Znth.
        apply (proj1 (Forall_nth (fun c : Z => c = 60 \/ c = 62) l) H12 (Z.to_nat i) 0).
        rewrite Zlength_correct in H5.
        lia. }
      rewrite Hzi in *.
      destruct Hpre_elem as [H60 | H62].
      + apply H1. exact H60.
      + apply H0. exact H62. }
    destruct Hfalse.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + assert (Hzi : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
      { apply app_Znth1. lia. }
      rewrite Hzi in *.
      assert (Hrec : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
      { unfold angle_level_upto, angle_level_upto_nat.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl.
        replace (Z.of_nat (Z.to_nat i)) with i by lia.
        reflexivity. }
      rewrite Hrec.
      match goal with H : Znth i l 0 = 62 |- _ => rewrite H end.
      assert (Hdelta : angle_delta 62 = -1) by (unfold angle_delta; reflexivity).
      rewrite Hdelta.
      lia.
    + assert (Hzi : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
      { apply app_Znth1. lia. }
      rewrite Hzi in *.
      assert (Hrec : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
      { unfold angle_level_upto, angle_level_upto_nat.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl.
        replace (Z.of_nat (Z.to_nat i)) with i by lia.
        reflexivity. }
      unfold angle_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z.eq_dec k i).
      * subst k.
        rewrite Hrec.
        match goal with H : Znth i l 0 = 62 |- _ => rewrite H end.
        assert (Hdelta : angle_delta 62 = -1) by (unfold angle_delta; reflexivity).
        rewrite Hdelta.
        lia.
      * match goal with H : (forall j, 0 <= j < i -> 0 <= angle_level_upto (j + 1) l) |- _ => apply (H k) end.
        lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + assert (Hzi : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
      { apply app_Znth1. lia. }
      rewrite Hzi in *.
      assert (Hrec : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
      { unfold angle_level_upto, angle_level_upto_nat.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl.
        replace (Z.of_nat (Z.to_nat i)) with i by lia.
        reflexivity. }
      rewrite Hrec.
      match goal with H : Znth i l 0 = 60 |- _ => rewrite H end.
      assert (Hdelta : angle_delta 60 = 1) by (unfold angle_delta; reflexivity).
      rewrite Hdelta.
      lia.
    + assert (Hzi : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
      { apply app_Znth1. lia. }
      rewrite Hzi in *.
      assert (Hrec : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
      { unfold angle_level_upto, angle_level_upto_nat.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl.
        replace (Z.of_nat (Z.to_nat i)) with i by lia.
        reflexivity. }
      unfold angle_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z.eq_dec k i).
      * subst k.
        rewrite Hrec.
        match goal with H : Znth i l 0 = 60 |- _ => rewrite H end.
        assert (Hdelta : angle_delta 60 = 1) by (unfold angle_delta; reflexivity).
        rewrite Hdelta.
        lia.
      * match goal with H : (forall j, 0 <= j < i -> 0 <= angle_level_upto (j + 1) l) |- _ => apply (H k) end.
        lia.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try dump_pre_spatial.
    all: try assumption.
    + unfold problem_56_spec, bool_of, angle_balanced, iff.
      simpl.
      apply conj.
      * intros _.
        apply conj.
        { assert (Hi : i = Zlength l) by (assert (Hzl : Zlength l = len) by assumption; lia).
          rewrite <- Hi. lia. }
        { assert (Hi : i = Zlength l) by (assert (Hzl : Zlength l = len) by assumption; lia).
          rewrite <- Hi. assumption. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try dump_pre_spatial.
    all: try assumption.
    + unfold problem_56_spec, bool_of, angle_balanced, iff.
      simpl.
      apply conj.
      * intros Hfalse. discriminate Hfalse.
      * intros [Hbalanced _].
        assert (Hi : i = Zlength l) by (assert (Hzl : Zlength l = len) by assumption; lia).
        rewrite <- Hi in Hbalanced.
        exfalso. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try dump_pre_spatial.
    all: try assumption.
    + unfold problem_56_spec, bool_of, angle_balanced, iff.
      simpl.
      apply conj.
      * intros Hfalse. discriminate Hfalse.
      * intros [_ Hnonneg].
        unfold angle_nonnegative_prefix in Hnonneg.
        assert (Hi_range : 0 <= i < Zlength l) by (assert (Hzl : Zlength l = len) by assumption; lia).
        specialize (Hnonneg i Hi_range).
        assert (Hzi : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
        { apply app_Znth1. assert (Hzl : Zlength l = len) by assumption. lia. }
        rewrite Hzi in *.
        assert (Hrec : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
        { unfold angle_level_upto, angle_level_upto_nat.
          replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
          simpl.
          replace (Z.of_nat (Z.to_nat i)) with i by lia.
          reflexivity. }
        rewrite Hrec in Hnonneg.
        match goal with H : Znth i l 0 = 62 |- _ => rewrite H in Hnonneg end.
        assert (Hdelta : angle_delta 62 = -1) by (unfold angle_delta; reflexivity).
        rewrite Hdelta in Hnonneg.
        exfalso. lia.
Qed.
