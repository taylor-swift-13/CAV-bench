Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260703_19154724082_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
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
  assert (Hsum_range : INT_MIN <= Znth i input_l 0 + Znth j input_l 0 <= INT_MAX).
  {
    match goal with
    | Hrange : pair_sum_int_range input_l l_size_pre |- _ =>
        unfold pair_sum_int_range in Hrange;
        apply Hrange;
        lia
    end.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hlen.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold scanned_i.
      intros p q Hp Hq Hp_lt_zero.
      lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold scanned_j.
      split.
      * match goal with
        | Hscan : scanned_i input_l l_size_pre i |- _ => exact Hscan
        end.
      * intros q Hiq Hqn Hqj.
        lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold scanned_j in H8.
      destruct H8 as [Hscan_i Hscan_j].
      unfold scanned_j.
      split.
      * exact Hscan_i.
      * intros q Hiq Hqn Hqj1.
        assert (Hq_case : q < j \/ q = j) by lia.
        destruct Hq_case as [Hlt | Heq].
        -- eapply Hscan_j; eauto.
        -- subst q.
           unfold pair_sum_zero.
           exact H
.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hj_eq : j = l_size_pre) by lia.
      repeat match goal with
      | Hscan : scanned_j input_l l_size_pre i j |- _ =>
          rewrite Hj_eq in Hscan;
          unfold scanned_j in Hscan;
          destruct Hscan as [Hscan_i Hscan_j]
      end.
      unfold scanned_i.
      intros p q Hp Hq Hp_i1.
      assert (Hp_case : p < i \/ p = i) by lia.
      destruct Hp_case as [Hlt | Heq].
      * eapply Hscan_i; eauto.
      * subst p.
        eapply Hscan_j; lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Hi_eq : i = l_size_pre) by lia.
      pose proof H5 as Hscan.
      rewrite Hi_eq in Hscan.
      unfold problem_43_spec.
      split.
      { intros [p [q [Hpneq [Hp_range [Hq_range Hsum]]]]].
        destruct Hp_range as [Hp0 Hpn].
        destruct Hq_range as [Hq0 Hqn].
        assert (Hpq : p < q \/ q < p) by lia.
        unfold scanned_i in Hscan.
        destruct Hpq as [Hpq | Hqp].
        - assert (Hpq_range : 0 <= p < q) by lia.
          assert (Hq_bound : q < l_size_pre) by lia.
          assert (Hp_bound : p < l_size_pre) by lia.
          specialize (Hscan p q Hpq_range Hq_bound Hp_bound).
          unfold pair_sum_zero in Hscan.
          lia.
        - assert (Hqp_range : 0 <= q < p) by lia.
          assert (Hp_bound : p < l_size_pre) by lia.
          assert (Hq_bound : q < l_size_pre) by lia.
          specialize (Hscan q p Hqp_range Hp_bound Hq_bound).
          unfold pair_sum_zero in Hscan.
          lia. }
      { intro Hfalse.
        discriminate. }
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_43_spec.
      split.
      { intros _.
        reflexivity. }
      { intros _.
        exists i, j.
        repeat split; lia. }
Qed.
