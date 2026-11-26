Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_0758128709_p082_prime_length Require Import p082_prime_length_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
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
  - cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold prime_prefix.
      intros d Hd.
      destruct Hd as [Hdlo Hdhi].
      lia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold prime_prefix in *.
      intros d Hd.
      assert (d < i \/ d = i) by lia.
      destruct H9 as [Hlt | Heq].
      * apply H8; lia.
      * subst d. exact H.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      rewrite H2.
      simpl.
      split.
      * intros _.
        split.
        -- exact H0.
        -- intros d Hd.
           destruct Hd as [Hdlo Hdsq].
           apply H7.
           nia.
      * intros _.
        reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      rewrite H3.
      simpl.
      split.
      * discriminate.
      * intros Hprime.
        destruct Hprime as [Hprime_lo Hprime].
        specialize (Hprime i).
        assert (2 <= i /\ i * i <= len) by lia.
        specialize (Hprime H9).
        contradiction.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      rewrite H4.
      simpl.
      split.
      * discriminate.
      * intros Hprime.
        destruct Hprime as [Hprime_lo _].
        rewrite <- H0 in Hprime_lo.
        lia.
Qed.
