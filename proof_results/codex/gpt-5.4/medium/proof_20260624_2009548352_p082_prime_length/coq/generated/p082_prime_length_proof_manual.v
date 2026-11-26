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
From SimpleC.EE.CAV.proof_20260624_2009548352_p082_prime_length Require Import p082_prime_length_goal.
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
  unfold p082_prime_length_safety_wit_4.
  intros.
  entailer!.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Proof.
  unfold p082_prime_length_entail_wit_1, prime_prefix.
  intros.
  entailer!.
  subst retval.
  cancel.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  unfold p082_prime_length_entail_wit_2, prime_prefix.
  intros.
  entailer!.
  intros d Hd.
  destruct (Z.eq_dec d i) as [-> | Hneq].
  - exact H.
  - apply H8. lia.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  unfold p082_prime_length_return_wit_1, problem_82_spec, bool_of, prime_len, prime_prefix.
  intros.
  entailer!.
  split.
  - intros _.
    split.
    + lia.
    + intros d [Hd1 Hd2].
      rewrite H0 in Hd2.
      rewrite H0.
      assert (d < i) by nia.
      apply H7. lia.
  - intros _. reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  unfold p082_prime_length_return_wit_2, problem_82_spec, bool_of, prime_len.
  intros.
  entailer!.
  split.
  - discriminate.
  - intros [_ Hprime].
    exfalso.
    specialize (Hprime i).
    assert (2 <= i /\ i * i <= Zlength l).
    { rewrite H1. lia. }
    specialize (Hprime H9).
    rewrite H1 in Hprime.
    rewrite H in Hprime.
    contradiction Hprime; reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  unfold p082_prime_length_return_wit_3, problem_82_spec, bool_of, prime_len.
  intros.
  entailer!.
Qed.
