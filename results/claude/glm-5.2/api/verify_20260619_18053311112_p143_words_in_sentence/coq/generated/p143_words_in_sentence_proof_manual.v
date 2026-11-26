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
From SimpleC.EE.CAV.verify_20260619_18053311112_p143_words_in_sentence Require Import p143_words_in_sentence_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p143_words_in_sentence.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Ltac basic_solve :=
  pre_process;
  repeat first [ progress subst | split_pure_spatial | split_pures | dump_pre_spatial | cancel | apply derivable1_refl | reflexivity | assumption | lia | auto ].

Lemma proof_of_is_prime_len_entail_wit_1 : is_prime_len_entail_wit_1.
Proof.
  unfold is_prime_len_entail_wit_1. intros. pre_process. split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel ((( &( "composite" ) )) # Int |->_).
  - split_pures; dump_pre_spatial; try assumption.
    unfold prime_len_flag, is_prime_bool.
    assert (Z.to_nat len_pre <= 1)%nat by lia.
    destruct (Z.to_nat len_pre) as [|[|m]]; simpl; try reflexivity; lia.
Qed.

Lemma proof_of_is_prime_len_entail_wit_2 : is_prime_len_entail_wit_2.
Proof.
  unfold is_prime_len_entail_wit_2. intros. pre_process. Left.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; try lia].
  unfold prime_loop_state. split; intros Hc; [lia|]. destruct Hc as [d [? _]]. lia.
Qed.


Lemma proof_of_is_prime_len_entail_wit_3_1 : is_prime_len_entail_wit_3_1.
Proof.
  unfold is_prime_len_entail_wit_3_1. intros. pre_process. Right. split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try lia.
  unfold prime_loop_state in *. split; intros _.
  - exists j. split; [lia|assumption].
  - reflexivity.
Qed.

Lemma proof_of_is_prime_len_entail_wit_3_2 : is_prime_len_entail_wit_3_2.
Proof.
  unfold is_prime_len_entail_wit_3_2. intros. pre_process. Right. split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try lia.
  unfold prime_loop_state in *. split; intros _.
  - destruct (proj1 H6 H5) as [d [Hd1 Hd2]]. exists d. split; [lia|assumption].
  - reflexivity.
Qed.

Lemma proof_of_is_prime_len_entail_wit_3_3 : is_prime_len_entail_wit_3_3.
Proof.
  unfold is_prime_len_entail_wit_3_3. intros. pre_process. Right. split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try lia.
  unfold prime_loop_state in *. split; intros _.
  - destruct (proj1 H6 H5) as [d [Hd1 Hd2]]. exists d. split; [lia|assumption].
  - assumption.
Qed.

Lemma proof_of_is_prime_len_entail_wit_3_4 : is_prime_len_entail_wit_3_4.
Proof.
  unfold is_prime_len_entail_wit_3_4. intros. pre_process. Left. split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try lia.
  unfold prime_loop_state in *. split; intros Hc.
  - lia.
  - destruct Hc as [d [Hd1 Hd2]]. assert (d < j \/ d = j) as Hdj by lia.
    destruct Hdj as [Hdj|Hdj].
    + assert (composite = 1) by (apply (proj2 H6); exists d; split; [lia|assumption]). lia.
    + subst d. contradiction.
Qed.

Lemma proof_of_is_prime_len_entail_wit_4 : is_prime_len_entail_wit_4.
Proof.
  basic_solve.
Qed.

Lemma proof_of_is_prime_len_entail_wit_5 : is_prime_len_entail_wit_5.
Proof.
  basic_solve.
Qed.

Lemma proof_of_is_prime_len_return_wit_1 : is_prime_len_return_wit_1.
Proof.
  basic_solve.
Qed.

Lemma proof_of_is_prime_len_return_wit_2 : is_prime_len_return_wit_2.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_1 : p143_words_in_sentence_entail_wit_1.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_3 : p143_words_in_sentence_entail_wit_3.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_4 : p143_words_in_sentence_entail_wit_4.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_5 : p143_words_in_sentence_entail_wit_5.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_6_1 : p143_words_in_sentence_entail_wit_6_1.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_6_2 : p143_words_in_sentence_entail_wit_6_2.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_6_3 : p143_words_in_sentence_entail_wit_6_3.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_6_4 : p143_words_in_sentence_entail_wit_6_4.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_7 : p143_words_in_sentence_entail_wit_7.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_8_2 : p143_words_in_sentence_entail_wit_8_2.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_8_3 : p143_words_in_sentence_entail_wit_8_3.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_8_4 : p143_words_in_sentence_entail_wit_8_4.
Proof.
  basic_solve.
Qed.

Lemma proof_of_p143_words_in_sentence_return_wit_1 : p143_words_in_sentence_return_wit_1.
Proof.
  basic_solve.
Qed.
