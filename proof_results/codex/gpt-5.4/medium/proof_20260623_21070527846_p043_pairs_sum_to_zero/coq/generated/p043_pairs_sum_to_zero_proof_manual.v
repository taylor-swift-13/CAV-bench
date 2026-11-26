Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260623_21070527846_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p043_pairs_sum_to_zero.
Local Open Scope sac.

Ltac find_pair_sum_int_range :=
  match goal with
  | H: pair_sum_int_range _ _ |- _ => H
  end.

Ltac find_scanned_i :=
  match goal with
  | H: scanned_i _ _ _ |- _ => H
  end.

Ltac find_scanned_j :=
  match goal with
  | H: scanned_j _ _ _ _ |- _ => H
  end.

Lemma proof_of_p043_pairs_sum_to_zero_safety_wit_4 : p043_pairs_sum_to_zero_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | H: pair_sum_int_range input_l l_size_pre |- _ =>
      unfold pair_sum_int_range in H;
      specialize (H i j ltac:(lia) ltac:(lia));
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H: pair_sum_int_range input_l l_size_pre |- _ =>
      unfold pair_sum_int_range in H;
      specialize (H i j ltac:(lia) ltac:(lia));
      lia
    end.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: 0 <= l_size_pre |- _ => exact H
      end.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      unfold scanned_i.
      intros p q Hpq Hqn Hpi.
      lia.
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
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      unfold scanned_j.
      split.
      * match goal with
        | H: scanned_i input_l l_size_pre i |- _ => exact H
        end.
      * intros q Hiq Hqn Hqj.
        match goal with
        | H: scanned_i input_l l_size_pre i |- _ =>
          unfold scanned_i in H;
          apply (H i q); lia
        end.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel ((( &( "j" ) )) # Int  |->_).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      intros p q Hpq Hqn Hpi1.
      match goal with
      | H: scanned_j input_l l_size_pre i j |- _ =>
        unfold scanned_j in H; destruct H as [Hsi Hsj]
      end.
      destruct (Z_lt_ge_dec p i).
      * apply Hsi; lia.
      * assert (p = i) by lia.
        subst p.
        apply Hsj; lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      unfold scanned_j.
      split.
      * match goal with
        | H: scanned_j input_l l_size_pre i j |- _ =>
          destruct H as [Hsi _]; exact Hsi
        end.
      * intros q Hiq Hqn Hqj1.
        match goal with
        | H: scanned_j input_l l_size_pre i j |- _ =>
          destruct H as [_ Hsj]
        end.
        destruct (Z_lt_ge_dec q j).
        -- apply Hsj; lia.
        -- assert (q = j) by lia.
           subst q.
           unfold pair_sum_zero.
           intro Hsum.
           match goal with
           | H0: Znth i input_l 0 + Znth j input_l 0 <> 0 |- _ =>
             apply H0; exact Hsum
           end.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_43_spec.
      cbn.
      split.
      * intros Hex.
        destruct Hex as [i0 [j0 [Hij [Hi_range [Hj_range Hsum]]]]].
        assert (i = l_size_pre) by lia.
        destruct Hi_range as [Hi0 HiLen].
        destruct Hj_range as [Hj0 HjLen].
        rewrite Hlen in HiLen, HjLen.
        unfold scanned_i in H3.
        destruct (Z_lt_ge_dec i0 j0) as [Hij_lt | Hij_ge].
        -- assert (Hnz : ~ pair_sum_zero input_l i0 j0).
           { apply (H3 i0 j0); lia. }
           unfold pair_sum_zero in Hnz.
           exfalso. apply Hnz. exact Hsum.
        -- assert (Hji_lt : j0 < i0) by lia.
           assert (Hnz : ~ pair_sum_zero input_l j0 i0).
           { apply (H3 j0 i0); lia. }
           unfold pair_sum_zero in Hnz.
           exfalso.
           apply Hnz.
           rewrite Z.add_comm.
           exact Hsum.
      * intro Hfalse.
        discriminate Hfalse.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. discriminate.
    + dump_pre_spatial.
      unfold problem_43_spec.
      cbn.
      split.
      * intros _. reflexivity.
      * intro Htrue.
        exists i, j.
        repeat split.
        -- lia.
        -- lia.
        -- rewrite Hlen. lia.
        -- lia.
        -- rewrite Hlen. lia.
        -- exact H.
Qed.
