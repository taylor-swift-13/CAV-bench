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
From SimpleC.EE.CAV.proof_20260624_0037019494_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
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
  subst retval.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold angle_nonnegative_prefix.
    intros k Hk.
    lia.
Qed. 

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hbracket : Znth i l 0 = 60 \/ Znth i l 0 = 62).
  {
    assert (Hforall :
      forall xs j,
        Forall (fun c => c = 60 \/ c = 62) xs ->
        0 <= j < Zlength xs ->
        Znth j xs 0 = 60 \/ Znth j xs 0 = 62).
    {
      induction xs as [|x xs IH]; intros j Hpre Hrange.
      - exfalso.
        rewrite Zlength_nil in Hrange.
        lia.
      - inversion Hpre; subst.
        destruct (Z.eq_dec j 0).
        + subst j. simpl. auto.
        + rewrite Znth_cons by lia.
          apply IH; [assumption |].
          rewrite Zlength_cons in Hrange.
          lia.
    }
    apply Hforall; [exact H7 |].
    rewrite H5.
    lia.
  }
  rewrite app_Znth1 in H0 by lia.
  rewrite app_Znth1 in H1 by lia.
  destruct Hbracket; contradiction.
Qed. 

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  rewrite app_Znth1 in H0 by lia.
  assert (Hstep :
    angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
  {
    unfold angle_level_upto.
    replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat.
    2:{
      rewrite Z2Nat.inj_add by lia.
      reflexivity.
    }
    replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
    reflexivity.
  }
  entailer!.
  - unfold angle_nonnegative_prefix.
    intros k Hk.
    assert (k < i \/ k = i) by lia.
    destruct H14 as [Hlt | Heq].
    + apply H13. lia.
    + subst k.
      rewrite Hstep.
      rewrite <- H12.
      rewrite H0.
      unfold angle_delta; simpl.
      lia.
  - rewrite Hstep.
    rewrite <- H12.
    rewrite H0.
    unfold angle_delta; simpl.
    lia.
Qed. 

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  rewrite app_Znth1 in H0 by lia.
  assert (Hstep :
    angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
  {
    unfold angle_level_upto.
    replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat.
    2:{
      rewrite Z2Nat.inj_add by lia.
      reflexivity.
    }
    replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
    reflexivity.
  }
  entailer!.
  - unfold angle_nonnegative_prefix.
    intros k Hk.
    assert (k < i \/ k = i) by lia.
    destruct H13 as [Hlt | Heq].
    + apply H12. lia.
    + subst k.
      rewrite Hstep.
      rewrite <- H11.
      rewrite H0.
      unfold angle_delta; simpl.
      lia.
  - rewrite Hstep.
    rewrite <- H11.
    rewrite H0.
    unfold angle_delta; simpl.
    lia.
Qed. 

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  subst level.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hchar :
    forall j, 0 <= j < len -> Znth j l 0 = 60 \/ Znth j l 0 = 62).
  {
    assert (Hforall :
      forall xs j,
        Forall (fun c => c = 60 \/ c = 62) xs ->
        0 <= j < Zlength xs ->
        Znth j xs 0 = 60 \/ Znth j xs 0 = 62).
    {
      induction xs as [|x xs IH]; intros j Hpre Hrange.
      - exfalso.
        rewrite Zlength_nil in Hrange.
        lia.
      - inversion Hpre; subst.
        destruct (Z.eq_dec j 0).
        + subst j. simpl. auto.
        + rewrite Znth_cons by lia.
          apply IH; [assumption |].
          rewrite Zlength_cons in Hrange.
          lia.
    }
    intros j Hj.
    apply Hforall; [exact H5 |].
    rewrite H3.
    exact Hj.
  }
  entailer!.
  - unfold problem_56_spec, bool_of, angle_balanced.
    split.
    + intros _.
      split.
      * rewrite H3.
        symmetry.
        exact H10.
      * rewrite H3.
        exact H11.
    + intros _.
      reflexivity.
  - intros k Hk.
    destruct (Hchar k Hk); lia.
Qed. 

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process; entailer!.
Qed. 
