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
From SimpleC.EE.CAV.verify_20260619_19292524899_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p040_triples_sum_to_zero.
Local Open Scope sac.

Ltac solve_triple_range :=
  dump_pre_spatial;
  match goal with
  | H : triple_sum_int_range ?l ?n |- _ =>
      let H0 := fresh "Hrng" in
      destruct (H _ _ _ ltac:(lia) ltac:(lia) ltac:(lia)) as [H0 H0];
      lia
  end.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_6 : p040_triples_sum_to_zero_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    pose proof (H3 i j k ltac:(lia) ltac:(lia) ltac:(lia)) as [_ [? ?]]; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    pose proof (H3 i j k ltac:(lia) ltac:(lia) ltac:(lia)) as [[? ?] _]; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; unfold scanned_i, triple_sum_zero; intros; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_2 : p040_triples_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold scanned_j; split; [match goal with H : scanned_i _ _ _ |- _ => exact H end|].
    intros; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold scanned_k; split; [match goal with H : scanned_j _ _ _ _ |- _ => exact H end|].
    intros; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_4 : p040_triples_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply_l_atomic (store_int_undef_store_int (&( "k" )) k).
    cancel ((( &( "k" ) )) # Int |->_).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold scanned_j.
    unfold scanned_k in H9.
    destruct H9 as [Hsj Hsk].
    unfold scanned_j in Hsj.
    destruct Hsj as [Hsi Hsj].
    split; [exact Hsi|].
    intros q r Hiq Hqr Hrn Hq.
    destruct (Z_lt_ge_dec q j).
    + apply Hsj; lia.
    + assert (q = j) by lia; subst q.
      apply Hsk; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold scanned_k.
    unfold scanned_k in H10.
    destruct H10 as [Hsj Hsk].
    split; [exact Hsj|].
    intros r Hjr Hrk.
    destruct (Z_lt_ge_dec r k).
    + apply Hsk; lia.
    + assert (r = k) by lia; subst r.
      unfold triple_sum_zero; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_6 : p040_triples_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply_l_atomic (store_int_undef_store_int (&( "j" )) j).
    cancel ((( &( "j" ) )) # Int |->_).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold scanned_i.
    unfold scanned_j in H8.
    destruct H8 as [Hsi Hsj].
    intros p q r Hpq Hqr Hrn Hp.
    destruct (Z_lt_ge_dec p i).
    + apply Hsi; lia.
    + assert (p = i) by lia; subst p.
      apply Hsj; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_1 : p040_triples_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold problem_40_spec.
    split; intro Hexists.
    + destruct Hexists as [p [q [r [Hneq1 [Hneq2 [Hneq3 [Hp [Hq [Hr Hsum]]]]]]]]].
      unfold scanned_i in H6.
      assert (p < i /\ q < i /\ r < i) by lia.
      assert ((p < q /\ q < r) \/ (p < r /\ r < q) \/
              (q < p /\ p < r) \/ (q < r /\ r < p) \/
              (r < p /\ p < q) \/ (r < q /\ q < p)) as Horder by lia.
      destruct Horder as [[? ?]|[[? ?]|[[? ?]|[[? ?]|[[? ?]|[? ?]]]]]].
      * assert (Hno : ~ triple_sum_zero input_l p q r) by (apply H6; lia).
        unfold triple_sum_zero in Hno; lia.
      * assert (Hno : ~ triple_sum_zero input_l p r q) by (apply H6; lia).
        unfold triple_sum_zero in Hno; lia.
      * assert (Hno : ~ triple_sum_zero input_l q p r) by (apply H6; lia).
        unfold triple_sum_zero in Hno; lia.
      * assert (Hno : ~ triple_sum_zero input_l q r p) by (apply H6; lia).
        unfold triple_sum_zero in Hno; lia.
      * assert (Hno : ~ triple_sum_zero input_l r p q) by (apply H6; lia).
        unfold triple_sum_zero in Hno; lia.
      * assert (Hno : ~ triple_sum_zero input_l r q p) by (apply H6; lia).
        unfold triple_sum_zero in Hno; lia.
    + discriminate.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_2 : p040_triples_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold problem_40_spec.
    split.
    + intro Hexists. reflexivity.
    + intro Htrue. exists i, j, k.
      repeat split; try lia.
Qed.
