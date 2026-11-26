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
From SimpleC.EE.CAV.verify_20260614_02121621322_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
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
  - dump_pre_spatial.
    match goal with H : pair_sum_int_range input_l l_size_pre |- _ =>
      unfold pair_sum_int_range in H; apply H; lia
    end.
  - dump_pre_spatial.
    match goal with H : pair_sum_int_range input_l l_size_pre |- _ =>
      unfold pair_sum_int_range in H; apply H; lia
    end.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold scanned_i. intros p q Hp Hq Hp'. lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold scanned_j. split.
      * match goal with H : scanned_i input_l l_size_pre i |- _ => exact H end.
      * intros q Hq1 Hq2 Hq3. lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | H : scanned_j input_l l_size_pre i j |- _ =>
          destruct H as [Hsi Hqj]
      end.
      unfold scanned_j. split.
      * match goal with H : scanned_i input_l l_size_pre i |- _ => exact H end.
      * intros q Hq1 Hq2 Hq3.
        assert (q < j \/ q = j) as Hdec by lia.
        destruct Hdec as [Hlt | Heq].
        { apply Hqj; lia. }
        { subst q. intros Hc. unfold pair_sum_zero in Hc. congruence. }
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply store_int_undef_store_int.
    cancel (&( "j" ) # Int |->_).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | H : scanned_j input_l l_size_pre i j |- _ =>
          destruct H as [Hsi Hqj]
      end.
      unfold scanned_i. intros p q Hp Hq Hp'.
      assert (p < i \/ p = i) as Hdec by lia.
      destruct Hdec as [Hlt | Heq].
      * apply Hsi; lia.
      * subst p. apply Hqj; lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_43_spec. split.
      * intros [p [q [Hneq [Hp [Hq Hsum]]]]].
        rewrite Hlen in Hp, Hq.
        assert (p < q \/ q < p) as Hord by lia.
        destruct Hord as [Hlt | Hlt].
        { exfalso.
          match goal with H : scanned_i input_l l_size_pre l_size_pre |- _ =>
            apply (H p q); try lia
          end.
          unfold pair_sum_zero. assumption. }
        { exfalso.
          match goal with H : scanned_i input_l l_size_pre l_size_pre |- _ =>
            apply (H q p); try lia
          end.
          unfold pair_sum_zero. rewrite Z.add_comm. assumption. }
      * intros Hf. discriminate Hf.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_43_spec. split.
      * intros _. reflexivity.
      * intros _. exists i, j. rewrite Hlen. repeat split; try lia.
Qed.
