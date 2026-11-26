Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_12345921656_p143_words_in_sentence Require Import p143_words_in_sentence_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p143_words_in_sentence.
Local Open Scope sac.

Lemma proof_of_is_prime_len_entail_wit_1 : is_prime_len_entail_wit_1.
Proof.
  unfold is_prime_len_entail_wit_1.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold prime_loop_state.
      split; intros H2.
      * discriminate.
      * destruct H2 as [d [H3 H4]].
        lia.
Qed.

Lemma proof_of_is_prime_len_entail_wit_2_1 : is_prime_len_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_is_prime_len_entail_wit_2_2 : is_prime_len_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_is_prime_len_return_wit_1 : is_prime_len_return_wit_1.
Proof. Admitted. 

Lemma proof_of_is_prime_len_return_wit_2 : is_prime_len_return_wit_2.
Proof. Admitted. 

Lemma proof_of_is_prime_len_return_wit_3 : is_prime_len_return_wit_3.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_safety_wit_21 : p143_words_in_sentence_safety_wit_21.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_safety_wit_23 : p143_words_in_sentence_safety_wit_23.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_safety_wit_30 : p143_words_in_sentence_safety_wit_30.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_1 : p143_words_in_sentence_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_3 : p143_words_in_sentence_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_4 : p143_words_in_sentence_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_5 : p143_words_in_sentence_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_6_1 : p143_words_in_sentence_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_6_2 : p143_words_in_sentence_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_6_3 : p143_words_in_sentence_entail_wit_6_3.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_6_4 : p143_words_in_sentence_entail_wit_6_4.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_7 : p143_words_in_sentence_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_8_1 : p143_words_in_sentence_entail_wit_8_1.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_8_2 : p143_words_in_sentence_entail_wit_8_2.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_8_3 : p143_words_in_sentence_entail_wit_8_3.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_entail_wit_9_2 : p143_words_in_sentence_entail_wit_9_2.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_return_wit_1 : p143_words_in_sentence_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_partial_solve_wit_5_pure : p143_words_in_sentence_partial_solve_wit_5_pure.
Proof. Admitted. 

Lemma proof_of_p143_words_in_sentence_partial_solve_wit_6_pure : p143_words_in_sentence_partial_solve_wit_6_pure.
Proof. Admitted. 
