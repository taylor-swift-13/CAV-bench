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
From SimpleC.EE.CAV.verify_20260626_17593121881_p082_prime_length Require Import p082_prime_length_goal.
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
  split_pure_spatial.
  - rewrite H0.
    cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - repeat split_pures; dump_pre_spatial; try lia; try assumption.
    unfold prime_prefix.
    intros d Hd.
    lia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - assert (i <= 46339) as Hi_le by nia.
    repeat split_pures; dump_pre_spatial; try lia; try nia; try assumption.
    unfold prime_prefix in *.
    intros d Hd.
    destruct (Z.eq_dec d i) as [Heq | Hneq].
    + subst d.
      exact H.
    + apply H10.
      lia.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - repeat split_pures; dump_pre_spatial; try assumption.
    unfold problem_82_spec, bool_of, prime_len.
    rewrite H4.
    simpl.
    split.
    + intros _.
      split.
      * lia.
      * intros d Hd.
        apply H9.
        destruct Hd as [Hd_low Hd_sq].
        split.
        -- lia.
        -- assert (d < i) by nia.
           lia.
    + intros _.
      reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - repeat split_pures; dump_pre_spatial; try assumption.
    unfold problem_82_spec, bool_of, prime_len.
    rewrite H5.
    simpl.
    split.
    + intros Hfalse.
      discriminate Hfalse.
    + intros [_ Hprime].
      specialize (Hprime i).
      assert (2 <= i /\ i * i <= len) as Hi_range by lia.
      specialize (Hprime Hi_range).
      rewrite H in Hprime.
      contradiction.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - repeat split_pures; dump_pre_spatial; try assumption.
    unfold problem_82_spec, bool_of, prime_len.
    rewrite H4.
    simpl.
    split.
    + intros Hfalse.
      discriminate Hfalse.
    + intros [Hprime_low _].
      lia.
Qed.
