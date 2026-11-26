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
From SimpleC.EE.CAV.verify_20260630_16532419256_p082_prime_length Require Import p082_prime_length_goal.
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

Lemma proof_of_p082_prime_length_safety_wit_8 : p082_prime_length_safety_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Proof.
  pre_process.
  rewrite H0. (* retval = len *)
  split_pure_spatial.
  cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  cancel.
  split_pures.
  dump_pre_spatial. lia.
  dump_pre_spatial. exact H3.
  dump_pre_spatial. lia.
  dump_pre_spatial. lia.
  dump_pre_spatial. exact H1.
  dump_pre_spatial.
  unfold prime_prefix.
  intros d Hd.
  lia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  cancel.
  split_pures.
  dump_pre_spatial. exact H1.
  dump_pre_spatial. exact H2.
  dump_pre_spatial. lia.
  dump_pre_spatial. replace ((i + 1 - 1) * (i + 1 - 1)) with (i * i) by lia. exact H0.
  dump_pre_spatial. exact H5.
  dump_pre_spatial.
  unfold prime_prefix in *.
  intros d Hd.
  assert (Hcases : d < i \/ d = i) by lia.
  destruct Hcases as [Hlt | Heq].
  apply H6. lia.
  subst d. exact H.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p HlenZ.
  rewrite Zlength_app in HlenZ.
  rewrite Zlength_cons in HlenZ.
  rewrite Zlength_nil in HlenZ.
  assert (HZl_len : Zlength l = len) by lia.
  split_pure_spatial.
  cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  cancel.
  split_pures.
  dump_pre_spatial. exact H4.
  dump_pre_spatial.
  unfold problem_82_spec, bool_of.
  rewrite Z.eqb_refl.
  split; intros _.
  unfold prime_len.
  rewrite HZl_len.
  split.
  exact H0.
  intros d Hd.
  destruct Hd as [Hd2 Hdsq].
  assert (Hd_lt_i : d < i) by nia.
  unfold prime_prefix in H5.
  apply H5.
  lia.
  reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p HlenZ.
  rewrite Zlength_app in HlenZ.
  rewrite Zlength_cons in HlenZ.
  rewrite Zlength_nil in HlenZ.
  assert (HZl_len : Zlength l = len) by lia.
  split_pure_spatial.
  cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  cancel.
  split_pures.
  dump_pre_spatial. exact H5.
  dump_pre_spatial.
  unfold problem_82_spec, bool_of, prime_len.
  rewrite HZl_len.
  change (Z.eqb 0 1) with false.
  split.
  - intros Heq. inversion Heq.
  - intros [Hlen2' Hforall].
    specialize (Hforall i (conj H3 H0)).
    exfalso.
    apply Hforall.
    exact H.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  cancel.
  split_pures.
  dump_pre_spatial. exact H1.
  dump_pre_spatial.
  unfold problem_82_spec, bool_of, prime_len.
  change (Z.eqb 0 1) with false.
  split.
  - intros Heq. inversion Heq.
  - intros [Hlen2' Hforall].
    assert (retval >= 2) by lia.
    lia.
Qed.

