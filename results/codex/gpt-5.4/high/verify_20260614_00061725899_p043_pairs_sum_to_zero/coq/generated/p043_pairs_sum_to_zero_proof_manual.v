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
From SimpleC.EE.CAV.verify_20260614_00061725899_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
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
  entailer!.
  all: unfold pair_sum_int_range in H8.
  all: specialize (H8 i j ltac:(lia) ltac:(lia)).
  all: lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - entailer!.
    unfold scanned_i, pair_sum_zero.
    intros.
    lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - entailer!.
    unfold scanned_j.
    split; [assumption|].
    intros q Hiq Hqn Hqj Hzero.
    lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - entailer!.
    match goal with
    | Hscan : scanned_j _ _ _ _ |- _ =>
        unfold scanned_j in Hscan;
        destruct Hscan as [Hscan_i Hscan_j]
    end.
    split; [assumption|].
    intros q Hiq Hqn Hqj1 Hzero.
    destruct (Z.eq_dec q j).
    + subst q.
      unfold pair_sum_zero in Hzero.
      lia.
    + exfalso.
      assert (Hqj : q < j) by lia.
      specialize (Hscan_j q Hiq Hqn Hqj).
      contradiction.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_5 : p043_pairs_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel ((( &( "j" ) )) # Int  |->_).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - entailer!.
    match goal with
    | Hscan : scanned_j _ _ _ _ |- _ =>
        unfold scanned_j in Hscan;
        destruct Hscan as [Hscan_i Hscan_j]
    end.
    unfold scanned_i.
    intros p q Hp Hq Hp1 Hzero.
    destruct (Z_lt_ge_dec p i).
    + eapply Hscan_i; eauto.
    + assert (p = i) by lia.
      subst p.
      exfalso.
      assert (Hqj : q < j) by lia.
      specialize (Hscan_j q ltac:(lia) Hq Hqj).
      contradiction.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_6 : p043_pairs_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - entailer!.
    assert (i = l_size_pre) by lia.
    subst i.
    exact H7.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - entailer!.
    unfold problem_43_spec.
    split.
    + intros [i0 [j0 [Hij [[Hi0 Hi1] [[Hj0 Hj1] Hsum]]]]].
      unfold scanned_i in H5.
      rewrite H1 in Hi1, Hj1.
      destruct (Z_lt_ge_dec i0 j0) as [Hijlt | Hijge].
      * pose proof (H5 i0 j0 ltac:(lia) ltac:(lia) ltac:(lia)) as Hcontra.
        unfold pair_sum_zero in Hcontra.
        contradiction.
      * assert (Hjilt : j0 < i0) by lia.
        pose proof (H5 j0 i0 ltac:(lia) ltac:(lia) ltac:(lia)) as Hcontra.
        unfold pair_sum_zero in Hcontra.
        assert (pair_sum_zero input_l j0 i0).
        { unfold pair_sum_zero. lia. }
        contradiction.
    + intros Hfalse.
      discriminate Hfalse.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - entailer!.
    unfold problem_43_spec.
    split.
    + intros _.
      reflexivity.
    + intros _.
      exists i, j.
      repeat split; auto; try lia.
Qed.
