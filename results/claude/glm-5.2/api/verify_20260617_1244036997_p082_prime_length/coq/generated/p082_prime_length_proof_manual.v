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
From SimpleC.EE.CAV.verify_20260617_1244036997_p082_prime_length Require Import p082_prime_length_goal.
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
  pre_process; nia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval.
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&("n")) # Int |-> len).
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold prime_prefix; intros d Hd; lia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto; try lia; try nia.
    unfold prime_prefix in *; intros d Hd.
    assert (Hcase: d < i \/ d = i) by lia.
    destruct Hcase as [Hlt | Heq].
    + apply H9; lia.
    + subst d; exact H.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_82_spec, bool_of.
    simpl.
    split; intro Hb.
    + rewrite H3.
      unfold prime_len, prime_prefix in *.
      split; [lia|].
      intros d Hd.
      apply H8.
      split; [lia|].
      destruct (Z_lt_ge_dec d i) as [Hdi|Hdi]; [assumption|].
      assert (i * i <= d * d) by (apply Z.mul_le_mono_nonneg; lia).
      lia.
    + reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_82_spec, bool_of.
    simpl.
    split; intro Hb.
    + discriminate Hb.
    + rewrite H4 in Hb.
      unfold prime_len in Hb.
      exfalso.
      destruct Hb as [_ Hprime].
      specialize (Hprime i).
      assert (Hdivisor: 2 <= i /\ i * i <= len) by lia.
      specialize (Hprime Hdivisor).
      congruence.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_82_spec, bool_of.
    simpl.
    split; intro Hb.
    + discriminate Hb.
    + rewrite H4 in Hb.
      unfold prime_len in Hb; lia.
Qed.
