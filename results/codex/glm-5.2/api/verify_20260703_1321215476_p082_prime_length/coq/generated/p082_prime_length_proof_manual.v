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
From SimpleC.EE.CAV.verify_20260703_1321215476_p082_prime_length Require Import p082_prime_length_goal.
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
  rewrite H0.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel ((&("n")) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. unfold prime_prefix. intros d Hd. lia.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold prime_prefix.
      intros d Hd.
      destruct (Z_lt_le_dec d i) as [Hdi | Hgei].
      * apply (H6 d).
        split; [lia | exact Hdi].
      * assert (d = i) by lia.
        subst d.
        exact H.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of.
      split.
      * intros _.
        rewrite H4.
        unfold prime_len.
        split.
        -- exact H2.
        -- intros d Hd.
           apply (H5 d).
           split.
           ++ destruct Hd as [Hd2 _]. exact Hd2.
           ++ nia.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of.
      split.
      * intros Habsurd. discriminate Habsurd.
      * intros Hprime.
        exfalso.
        rewrite H5 in Hprime.
        unfold prime_len in Hprime.
        destruct Hprime as [_ Hall].
        assert (Hi_range : 2 <= i /\ i * i <= len) by (split; [exact H1 | exact H0]).
        specialize (Hall i Hi_range).
        rewrite H in Hall.
        exact (Hall (eq_refl 0)).
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of.
      split.
      * intros Habsurd. discriminate Habsurd.
      * intros Hprime.
        exfalso.
        rewrite H4 in Hprime.
        unfold prime_len in Hprime.
        destruct Hprime as [H2le _].
        rewrite <- H0 in H2le.
        lia.
Qed.
