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
From SimpleC.EE.CAV.verify_20260623_23224126788_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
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
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&("l")) # Ptr |-> l_pre).
    cancel ((&("l_size")) # Int |-> l_size_pre).
    cancel ((&("i")) # Int |-> i).
    cancel ((&("j")) # Int |-> j).
  - split_pures.
    + unfold pair_sum_int_range in H4.
      assert (Hi_lt_j : 0 <= i < j) by lia.
      specialize (H4 i j Hi_lt_j).
      specialize (H4 H).
      destruct H4 as [_ Hbound].
      exact Hbound.
    + unfold pair_sum_int_range in H4.
      assert (Hi_lt_j : 0 <= i < j) by lia.
      specialize (H4 i j Hi_lt_j).
      specialize (H4 H).
      destruct H4 as [Hbound _].
      exact Hbound.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  Exists (i + 1).
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial.
      unfold scanned_i.
      intros p q Hp1 Hp2 Hq Hpi.
      lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial.
      unfold scanned_j.
      split.
      * exact H5.
      * intros q Hi_lt_q Hq_lt_n Hq_lt_j.
        lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial.
      unfold scanned_j.
      destruct H5 as [Hscan_i Hscan_j].
      split.
      * exact Hscan_i.
      * intros q Hi_lt_q Hq_lt_n Hq_lt_jp1.
        assert (Hq_le_j : q <= j) by lia.
        destruct (Z.eq_dec q j).
        -- subst q.
           unfold pair_sum_zero.
           dump_pre_spatial; exact H0.
        -- apply (Hscan_j q); [lia..|lia].
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial.
      unfold scanned_j in H5.
      destruct H5 as [Hscan_i Hscan_j].
      unfold scanned_i.
      intros p q Hp1 Hp2 Hq Hp_lt_ip1.
      assert (Hp_le_i : p <= i) by lia.
      destruct (Z.eq_dec p i).
      * subst p.
        apply (Hscan_j q); [lia..|].
        assert (Hj_eq : j = l_size_pre) by lia.
        subst j.
        lia.
      * unfold scanned_i in Hscan_i.
        eapply Hscan_i; [lia..|lia].
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial.
      unfold problem_43_spec.
      split.
      * intros [i' [j' [Hneq [Hi_bound [Hj_bound Hsum]]]]].
        assert (Hi'_lt_n : i' < l_size_pre) by lia.
        assert (Hp : 0 <= i' < j') by lia.
        assert (Hj'_lt_n : j' < l_size_pre) by lia.
        unfold scanned_i in H5.
        specialize (H5 i' j' Hp Hj'_lt_n Hi'_lt_n).
        apply H5.
        unfold pair_sum_zero.
        exact Hsum.
      * intro Htrue; destruct Htrue; reflexivity.
    + dump_pre_spatial.
      rewrite H0.
      reflexivity.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial.
      unfold problem_43_spec.
      split.
      * intros Hpair; exact Hpair.
      * intro.
        exists i, j.
        split; [lia |].
        split; [lia |].
        split; [lia |].
        dump_pre_spatial; exact H0.
    + dump_pre_spatial.
      discriminate.
Qed.
