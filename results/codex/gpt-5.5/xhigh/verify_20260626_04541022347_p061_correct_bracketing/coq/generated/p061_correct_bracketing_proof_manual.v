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
From SimpleC.EE.CAV.verify_20260626_04541022347_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&("n") # Int |-> len).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold paren_level_upto. simpl. reflexivity.
    + unfold paren_nonnegative_prefix. intros k ?H. lia.
Qed. 

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - rewrite app_Znth1 in H by lia.
    assert (Hstep: paren_level_upto (i + 1) l =
                   paren_level_upto i l + paren_delta (Znth i l 0)).
    {
      unfold paren_level_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      reflexivity.
    }
    split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Hstep. rewrite <- H11.
    unfold paren_delta.
    replace (Znth i l 0) with 40 by lia.
    cbn. lia.
Qed. 

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - rewrite app_Znth1 in H by lia.
    assert (Hstep: paren_level_upto (i + 1) l =
                   paren_level_upto i l + paren_delta (Znth i l 0)).
    {
      unfold paren_level_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      reflexivity.
    }
    split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Hstep. rewrite <- H12.
    unfold paren_delta.
    replace (Znth i l 0) with 41 by lia.
    cbn. lia.
Qed. 

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H0 by lia.
    assert (Hbad: False).
    {
      assert (Hin: In (Znth i l 0) l).
      {
        unfold Znth. apply nth_In.
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
      }
      unfold problem_61_pre in H6.
      rewrite Forall_forall in H6.
      specialize (H6 _ Hin).
      destruct H6; lia.
    }
    split_pures; dump_pre_spatial; try contradiction; try assumption; try lia.
Qed. 

Lemma proof_of_p061_correct_bracketing_entail_wit_3 : p061_correct_bracketing_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold paren_nonnegative_prefix in *.
    intros k Hk.
    assert (k < i \/ k = i) by lia.
    destruct H11 as [Hlt | Heq].
    + apply H8. lia.
    + subst k. rewrite <- H10. lia.
Qed. 

Lemma proof_of_p061_correct_bracketing_entail_wit_5 : p061_correct_bracketing_entail_wit_5.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (Hspec: problem_61_spec l 1).
  {
    unfold problem_61_spec, bool_of, paren_balanced.
    cbn. split; intros _.
    - split.
      + rewrite H2. rewrite <- H7. assumption.
      + rewrite H2. assumption.
    - reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
Qed. 

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (Hspec: problem_61_spec l 0).
  {
    unfold problem_61_spec, bool_of, paren_balanced.
    cbn. split; intros Hbal.
    - discriminate Hbal.
    - destruct Hbal as [Hbal _].
      rewrite H2 in Hbal.
      rewrite <- H7 in Hbal. lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
Qed. 

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (Hspec: problem_61_spec l 0).
  {
    unfold problem_61_spec, bool_of, paren_balanced.
    cbn. split; intros Hbal.
    - discriminate Hbal.
    - destruct Hbal as [_ Hpref].
      specialize (Hpref i).
      assert (0 <= i < Zlength l) by lia.
      specialize (Hpref H11).
      rewrite <- H10 in Hpref. lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
Qed. 
