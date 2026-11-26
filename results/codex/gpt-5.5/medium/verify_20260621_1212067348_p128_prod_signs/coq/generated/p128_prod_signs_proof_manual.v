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
From SimpleC.EE.CAV.verify_20260621_1212067348_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260621_1212067348_p128_prod_signs.deps Require Import p128_prod_signs.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_7 : p128_prod_signs_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - destruct H6 as [_ Hrange_sum].
    specialize (Hrange_sum (i + 1)).
    specialize (Hrange_sum ltac:(lia)).
    destruct H7 as [_ [Hsum _]].
    assert (sublist 0 (i + 1) input_l =
            sublist 0 i input_l ++ Znth i input_l 0 :: nil) as Hsub.
    { rewrite (sublist_split 0 (i + 1) i input_l); try lia.
      rewrite (@sublist_single Z 0 i input_l ltac:(lia)); reflexivity. }
    unfold sum_abs_prefix in *.
    rewrite Hsub in Hrange_sum.
    rewrite map_app in Hrange_sum.
    rewrite fold_right_app in Hrange_sum.
    simpl in Hrange_sum.
    assert (Hfold_sum: forall l acc,
      fold_right Z.add acc (map Z.abs l) =
      fold_right Z.add 0 (map Z.abs l) + acc).
    { intros l0 acc; induction l0; simpl; [lia | rewrite IHl0; lia]. }
    rewrite Hfold_sum in Hrange_sum.
    rewrite <- Hsum in Hrange_sum.
    lia.
  - destruct H6 as [_ Hrange_sum].
    specialize (Hrange_sum (i + 1)).
    specialize (Hrange_sum ltac:(lia)).
    destruct H7 as [_ [Hsum _]].
    assert (sublist 0 (i + 1) input_l =
            sublist 0 i input_l ++ Znth i input_l 0 :: nil) as Hsub.
    { rewrite (sublist_split 0 (i + 1) i input_l); try lia.
      rewrite (@sublist_single Z 0 i input_l ltac:(lia)); reflexivity. }
    unfold sum_abs_prefix in *.
    rewrite Hsub in Hrange_sum.
    rewrite map_app in Hrange_sum.
    rewrite fold_right_app in Hrange_sum.
    simpl in Hrange_sum.
    assert (Hfold_sum: forall l acc,
      fold_right Z.add acc (map Z.abs l) =
      fold_right Z.add 0 (map Z.abs l) + acc).
    { intros l0 acc; induction l0; simpl; [lia | rewrite IHl0; lia]. }
    rewrite Hfold_sum in Hrange_sum.
    rewrite <- Hsum in Hrange_sum.
    lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_13 : p128_prod_signs_safety_wit_13.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  destruct H9 as [_ [_ Hprods]].
  unfold prod_sgn_prefix in Hprods.
  assert (forall l : list Z,
    fold_right Z.mul 1 (map Z.sgn l) = -1 \/
    fold_right Z.mul 1 (map Z.sgn l) = 0 \/
    fold_right Z.mul 1 (map Z.sgn l) = 1) as Hsgn_bound.
  { induction l as [| a l IH]; simpl.
    - right; right; reflexivity.
    - destruct (Z.sgn_spec a) as [[_ Ha] | [[_ Ha] | [_ Ha]]];
        rewrite Ha; destruct IH as [IH | [IH | IH]]; rewrite IH; lia. }
  specialize (Hsgn_bound (sublist 0 i input_l)).
  destruct Hsgn_bound as [Hsgn_bound | [Hsgn_bound | Hsgn_bound]];
    rewrite <- Hprods in Hsgn_bound;
    rewrite Hsgn_bound; compute; congruence.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - destruct H5 as [_ Hrange_sum].
    destruct H6 as [Hi [Hsum Hprods]].
    assert (Hi_eq: i = Zlength input_l) by lia.
    rewrite Hi_eq in Hsum, Hprods.
    unfold sum_abs_prefix, prod_sgn_prefix in Hsum, Hprods.
    rewrite sublist_self in Hsum by reflexivity.
    rewrite sublist_self in Hprods by reflexivity.
    rewrite Hsum, Hprods.
    assert (0 <= fold_right Z.add 0 (map Z.abs input_l) <= INT_MAX).
    { specialize (Hrange_sum (Zlength input_l)).
      specialize (Hrange_sum ltac:(lia)).
      unfold sum_abs_prefix in Hrange_sum.
      rewrite sublist_self in Hrange_sum by reflexivity.
      exact Hrange_sum. }
    assert (forall l : list Z,
      fold_right Z.mul 1 (map Z.sgn l) = -1 \/
      fold_right Z.mul 1 (map Z.sgn l) = 0 \/
      fold_right Z.mul 1 (map Z.sgn l) = 1) as Hsgn_bound_all.
    { induction l as [| a l IH]; simpl.
      - right; right; reflexivity.
      - destruct (Z.sgn_spec a) as [[_ Ha] | [[_ Ha] | [_ Ha]]];
          rewrite Ha; destruct IH as [IH | [IH | IH]]; rewrite IH; lia. }
    specialize (Hsgn_bound_all input_l) as Hsgn_bound.
    destruct Hsgn_bound as [Hsgn_bound | [Hsgn_bound | Hsgn_bound]];
      rewrite Hsgn_bound; lia.
  - destruct H5 as [_ Hrange_sum].
    destruct H6 as [Hi [Hsum Hprods]].
    assert (Hi_eq: i = Zlength input_l) by lia.
    rewrite Hi_eq in Hsum, Hprods.
    unfold sum_abs_prefix, prod_sgn_prefix in Hsum, Hprods.
    rewrite sublist_self in Hsum by reflexivity.
    rewrite sublist_self in Hprods by reflexivity.
    rewrite Hsum, Hprods.
    assert (0 <= fold_right Z.add 0 (map Z.abs input_l) <= INT_MAX).
    { specialize (Hrange_sum (Zlength input_l)).
      specialize (Hrange_sum ltac:(lia)).
      unfold sum_abs_prefix in Hrange_sum.
      rewrite sublist_self in Hrange_sum by reflexivity.
      exact Hrange_sum. }
    assert (forall l : list Z,
      fold_right Z.mul 1 (map Z.sgn l) = -1 \/
      fold_right Z.mul 1 (map Z.sgn l) = 0 \/
      fold_right Z.mul 1 (map Z.sgn l) = 1) as Hsgn_bound_all.
    { induction l as [| a l IH]; simpl.
      - right; right; reflexivity.
      - destruct (Z.sgn_spec a) as [[_ Ha] | [[_ Ha] | [_ Ha]]];
          rewrite Ha; destruct IH as [IH | [IH | IH]]; rewrite IH; lia. }
    specialize (Hsgn_bound_all input_l) as Hsgn_bound.
    destruct Hsgn_bound as [Hsgn_bound | [Hsgn_bound | Hsgn_bound]];
      rewrite Hsgn_bound; lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
    rewrite Zsublist_nil by lia.
    simpl; lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    destruct H9 as [Hi [Hsum Hprods]].
    split; [lia | split].
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ Znth i input_l 0 :: nil) as Hsub.
      { rewrite (sublist_split 0 (i + 1) i input_l); try lia.
        rewrite (@sublist_single Z 0 i input_l ltac:(lia)); reflexivity. }
      unfold sum_abs_prefix in *.
      rewrite Hsub, map_app, fold_right_app.
      simpl.
      assert (Hfold_sum: forall l acc,
        fold_right Z.add acc (map Z.abs l) =
        fold_right Z.add 0 (map Z.abs l) + acc).
      { intros l0 acc; induction l0; simpl; [lia | rewrite IHl0; lia]. }
      rewrite Hfold_sum.
      rewrite <- Hsum, <- H1. lia.
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ Znth i input_l 0 :: nil) as Hsub.
      { rewrite (sublist_split 0 (i + 1) i input_l); try lia.
        rewrite (@sublist_single Z 0 i input_l ltac:(lia)); reflexivity. }
      unfold prod_sgn_prefix in *.
      rewrite Hsub, map_app, fold_right_app.
      simpl. rewrite Z.sgn_neg by lia.
      assert (Hfold_mul: forall l acc,
        fold_right Z.mul acc (map Z.sgn l) =
        fold_right Z.mul 1 (map Z.sgn l) * acc).
      { intros l0; induction l0; intros acc; simpl.
        - destruct acc; reflexivity.
        - rewrite IHl0. rewrite Z.mul_assoc. reflexivity. }
      rewrite Hfold_mul.
      rewrite <- Hprods. lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    destruct H9 as [Hi [Hsum Hprods]].
    split; [lia | split].
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ Znth i input_l 0 :: nil) as Hsub.
      { rewrite (sublist_split 0 (i + 1) i input_l); try lia.
        rewrite (@sublist_single Z 0 i input_l ltac:(lia)); reflexivity. }
      unfold sum_abs_prefix in *.
      rewrite Hsub, map_app, fold_right_app.
      simpl.
      assert (Hfold_sum: forall l acc,
        fold_right Z.add acc (map Z.abs l) =
        fold_right Z.add 0 (map Z.abs l) + acc).
      { intros l0 acc; induction l0; simpl; [lia | rewrite IHl0; lia]. }
      rewrite Hfold_sum.
      rewrite <- Hsum, <- H1. lia.
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ Znth i input_l 0 :: nil) as Hsub.
      { rewrite (sublist_split 0 (i + 1) i input_l); try lia.
        rewrite (@sublist_single Z 0 i input_l ltac:(lia)); reflexivity. }
      unfold prod_sgn_prefix in *.
      rewrite Hsub, map_app, fold_right_app.
      simpl.
      assert (0 < Znth i input_l 0) by lia.
      rewrite Z.sgn_pos by lia.
      assert (Hfold_mul: forall l acc,
        fold_right Z.mul acc (map Z.sgn l) =
        fold_right Z.mul 1 (map Z.sgn l) * acc).
      { intros l0; induction l0; intros acc; simpl.
        - destruct acc; reflexivity.
        - rewrite IHl0. rewrite Z.mul_assoc. reflexivity. }
      rewrite Hfold_mul.
      rewrite <- Hprods. lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    destruct H9 as [Hi [Hsum Hprods]].
    split; [lia | split].
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ Znth i input_l 0 :: nil) as Hsub.
      { rewrite (sublist_split 0 (i + 1) i input_l); try lia.
        rewrite (@sublist_single Z 0 i input_l ltac:(lia)); reflexivity. }
      unfold sum_abs_prefix in *.
      rewrite Hsub, map_app, fold_right_app.
      simpl.
      assert (Hfold_sum: forall l acc,
        fold_right Z.add acc (map Z.abs l) =
        fold_right Z.add 0 (map Z.abs l) + acc).
      { intros l0 acc; induction l0; simpl; [lia | rewrite IHl0; lia]. }
      rewrite Hfold_sum.
      rewrite <- Hsum, <- H1. lia.
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ Znth i input_l 0 :: nil) as Hsub.
      { rewrite (sublist_split 0 (i + 1) i input_l); try lia.
        rewrite (@sublist_single Z 0 i input_l ltac:(lia)); reflexivity. }
      unfold prod_sgn_prefix in *.
      rewrite Hsub, map_app, fold_right_app.
      simpl. rewrite Z.sgn_null by lia.
      assert (Hfold_mul: forall l acc,
        fold_right Z.mul acc (map Z.sgn l) =
        fold_right Z.mul 1 (map Z.sgn l) * acc).
      { intros l0; induction l0; intros acc; simpl.
        - destruct acc; reflexivity.
        - rewrite IHl0. rewrite Z.mul_assoc. reflexivity. }
      rewrite Hfold_mul.
      lia.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial.
    destruct H6 as [Hi [Hsum Hprods]].
    assert (Hi_eq: i = Zlength input_l) by lia.
    assert (input_l <> nil).
    { intro Hnil. rewrite Hnil, Zlength_nil in *; lia. }
    unfold problem_128_spec.
    destruct input_l as [| x xs]; [contradiction |].
    unfold sum_abs_prefix, prod_sgn_prefix in Hsum, Hprods.
    rewrite Hi_eq in Hsum, Hprods.
    rewrite sublist_self in Hsum by reflexivity.
    rewrite sublist_self in Hprods by reflexivity.
    rewrite Hsum, Hprods.
    reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial.
    unfold problem_128_spec.
    destruct input_l as [| x xs].
    + reflexivity.
    + rewrite Zlength_cons in H2.
      pose proof (Zlength_nonneg xs).
      lia.
Qed.

Lemma proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - destruct H5 as [Hrange _].
    apply Hrange; lia.
  - destruct H5 as [Hrange _].
    apply Hrange; lia.
Qed.
