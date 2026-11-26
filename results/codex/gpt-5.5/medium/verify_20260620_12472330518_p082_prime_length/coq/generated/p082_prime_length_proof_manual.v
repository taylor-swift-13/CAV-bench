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
From SimpleC.EE.CAV.verify_20260620_12472330518_p082_prime_length Require Import p082_prime_length_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p082_prime_length.
Local Open Scope sac.

Lemma proof_of_p082_prime_length_safety_wit_4 : p082_prime_length_safety_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; auto; try nia.
    unfold problem_82_spec, bool_of, prime_len.
    split; intros Hcontra.
    + discriminate.
    + destruct Hcontra as [Hge _].
      rewrite H4 in Hge.
      nia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&("n"))) # Int |-> len).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; auto; try nia.
    unfold prime_prefix.
    intros d Hd.
    nia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_3 : p082_prime_length_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; auto; try nia.
    unfold problem_82_spec, bool_of, prime_len.
    split; intros Hcontra.
    + discriminate.
    + destruct Hcontra as [_ Hprime].
      rewrite H1 in Hprime.
      specialize (Hprime i).
      assert (2 <= i /\ i * i <= len) by nia.
      specialize (Hprime H8).
      congruence.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_4 : p082_prime_length_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; auto; try nia.
    unfold prime_prefix in *.
    intros d Hd.
    assert (2 <= d < i \/ d = i) by nia.
    destruct H8 as [Hdlt | ->].
    + apply H6; lia.
    + assumption.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_5 : p082_prime_length_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; auto; try nia.
    unfold prime_len.
    split; [nia|].
    intros d Hd.
    unfold prime_prefix in H5.
    apply H5.
    nia.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_82_spec, bool_of.
    rewrite Z.eqb_eq by lia.
    split; intros _.
    + rewrite H2.
      assumption.
    + reflexivity.
Qed.
