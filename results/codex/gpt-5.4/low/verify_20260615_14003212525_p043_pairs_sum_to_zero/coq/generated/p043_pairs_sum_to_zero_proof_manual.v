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
From SimpleC.EE.CAV.verify_20260615_14003212525_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p043_pairs_sum_to_zero.
Local Open Scope sac.

Lemma proof_of_p043_pairs_sum_to_zero_safety_wit_4 : p043_pairs_sum_to_zero_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial;
    match goal with
    | Hrange: pair_sum_int_range ?l ?n |- _ =>
        pose proof (Hrange i j ltac:(lia) ltac:(lia)) as Hsum;
        lia
    end.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact Hlen.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. rewrite Hlen. lia.
    + dump_pre_spatial.
      unfold scanned_i.
      intros p q Hp Hq Hp_lt Hpair.
      lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try solve [entailer!].
    entailer!.
    unfold scanned_j, scanned_i.
    split.
    + exact H8.
    + intros q Hiq Hqn Hqj Hpair.
      lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try solve [entailer!].
    entailer!.
    unfold scanned_j in H12.
    destruct H12 as [Hsi Hsj].
    split.
    + exact Hsi.
    + intros q Hiq Hqn Hqj1 Hpair.
      assert (Hcase: q < j \/ q = j) by lia.
      destruct Hcase as [Hlt | Heq].
      * eapply Hsj; eauto; lia.
      * subst q.
        exact (H Hpair).
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_5 : p043_pairs_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    apply store_int_undef_store_int.
  - split_pures.
    all: try solve [entailer!].
    entailer!.
    match goal with
    | Hsc : scanned_j _ _ _ _ |- _ =>
        unfold scanned_j in Hsc;
        destruct Hsc as [Hsi Hsj]
    end.
    unfold scanned_i.
    intros p q Hp Hq Hp_lt.
    assert (Hcase: p < i \/ p = i) by lia.
    destruct Hcase as [Hp_lt_i | Hp_eq_i].
    + eapply Hsi; eauto; lia.
    + subst p.
      eapply Hsj; eauto; lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try solve [entailer!].
    entailer!.
    unfold problem_43_spec.
    split.
    + intros [p [q [Hpq [Hp [Hq Hsum]]]]].
      match goal with
      | Hsc : scanned_i _ _ _ |- _ =>
          unfold scanned_i in Hsc
      end.
      assert (p < q \/ q < p) by lia.
      destruct H9 as [Hpq_lt | Hqp_lt].
      * specialize (H8 p q ltac:(lia) ltac:(lia) ltac:(lia)).
        unfold pair_sum_zero in H8.
        exfalso.
        apply H8.
        exact Hsum.
      * specialize (H8 q p ltac:(lia) ltac:(lia) ltac:(lia)).
        unfold pair_sum_zero in H8.
        exfalso.
        apply H8.
        lia.
    + intros Heq.
      discriminate.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try solve [entailer!].
    entailer!.
    unfold problem_43_spec.
    split.
    + intros _.
      reflexivity.
    + intros _.
      exists i, j.
      repeat split; try lia.
Qed.
