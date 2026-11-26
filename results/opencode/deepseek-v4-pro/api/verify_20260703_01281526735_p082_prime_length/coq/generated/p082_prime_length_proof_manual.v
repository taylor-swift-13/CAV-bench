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
From SimpleC.EE.CAV.verify_20260703_01281526735_p082_prime_length Require Import p082_prime_length_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p082_prime_length.
Local Open Scope sac.

Lemma proof_of_p082_prime_length_safety_wit_4 : p082_prime_length_safety_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  entailer!.
  unfold prime_prefix.
  intros d Hd.
  lia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial; [ cancel | split_pures ].
  { dump_pre_spatial. lia. }
  { dump_pre_spatial. exact H2. }
  { dump_pre_spatial. lia. }
  { dump_pre_spatial.
    assert (46340 * 46340 = 2147395600) by (compute; reflexivity).
    nia. }
  { dump_pre_spatial.
    unfold prime_prefix.
    intros d Hd.
    assert (d < i \/ d = i) as [Hlt | Heq] by lia.
    - apply H5. lia.
    - subst d. exact H. }
  { dump_pre_spatial. exact H6. }
  { dump_pre_spatial. exact H7. }
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial; [ cancel | split_pures ].
  { dump_pre_spatial. exact H6. }
  { dump_pre_spatial.
    unfold problem_82_spec, bool_of, prime_len.
    rewrite H5.
    split; [intros _ | intros [Hlen Hforall] ].
    - split; [lia | intros d Hd].
      destruct Hd as [Hd_low Hd_sq].
      assert (d < i) by nia.
      apply H4. lia.
    - reflexivity. }
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial; [ cancel | split_pures ].
  { dump_pre_spatial. exact H7. }
  { dump_pre_spatial.
    unfold problem_82_spec, bool_of, prime_len.
    rewrite H6.
    split; [intros Heq; discriminate Heq | intros [Hlen Hforall] ].
    exfalso.
    assert (Hi_cond : 2 <= i /\ i * i <= len) by (split; lia).
    apply Hforall in Hi_cond.
    rewrite H in Hi_cond.
    apply Hi_cond; reflexivity. }
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial; [ cancel | split_pures ].
  { dump_pre_spatial. exact H1. }
  { dump_pre_spatial.
    unfold problem_82_spec, bool_of, prime_len.
    rewrite H4.
    split; [intros Heq; discriminate Heq | intros [Hlen _] ].
    lia. }
Qed.

