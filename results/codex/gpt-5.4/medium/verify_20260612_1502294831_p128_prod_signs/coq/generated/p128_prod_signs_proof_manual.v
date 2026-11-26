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
From SimpleC.EE.CAV.verify_20260612_1502294831_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p128_prod_signs.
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
  match goal with
  | Hprefix : prod_signs_prefix _ _ _ _ |- _ =>
      destruct Hprefix as [_ [Hsum Hprod]]
  end.
  match goal with
  | Hrange : prod_signs_int_range _ |- _ =>
      destruct Hrange as [_ Hsum_range]
  end.
  assert (Hnext_range : 0 <= sum_abs_prefix (i + 1) input_l <= INT_MAX).
  { apply Hsum_range. lia. }
  assert (Hsum_step : sum + retval = sum_abs_prefix (i + 1) input_l).
  {
    rewrite Hsum.
    match goal with
    | Hretval : retval = Zabs (Znth i input_l 0) |- _ => rewrite Hretval
    end.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app, fold_right_app. simpl.
    remember (map Zabs (sublist 0 i input_l)) as xs.
    clear Heqxs.
    induction xs; simpl; lia.
  }
  assert (Hret_bound : 0 <= sum + retval <= INT_MAX).
  { rewrite Hsum_step. exact Hnext_range. }
  entailer!.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_13 : p128_prod_signs_safety_wit_13.
Proof.
  pre_process.
  match goal with
  | Hprefix : prod_signs_prefix _ _ _ _ |- _ =>
      destruct Hprefix as [_ [_ Hprod]]
  end.
  assert (Hprod_bound : -1 <= prods <= 1).
  {
    rewrite Hprod.
    unfold prod_sgn_prefix.
    remember (sublist 0 i input_l) as sl.
    clear Heqsl.
    induction sl as [|a sl IH]; simpl.
    - lia.
    - destruct a.
      + simpl. lia.
      + simpl. destruct (fold_right Z.mul 1 (map Z.sgn sl)); lia.
      + simpl. destruct (fold_right Z.mul 1 (map Z.sgn sl)); lia.
  }
  assert (Hneq : prods <> INT_MIN) by lia.
  entailer!.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Proof.
  pre_process.
  match goal with
  | Hprefix : prod_signs_prefix _ _ _ _ |- _ =>
      destruct Hprefix as [_ [Hsum Hprod]]
  end.
  match goal with
  | Hrange : prod_signs_int_range _ |- _ =>
      destruct Hrange as [_ Hsum_range]
  end.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Hsum_bound : 0 <= sum <= INT_MAX).
  { rewrite Hsum. apply Hsum_range. lia. }
  assert (Hprod_bound : -1 <= prods <= 1).
  {
    rewrite Hprod.
    unfold prod_sgn_prefix.
    remember (sublist 0 arr_size_pre input_l) as sl.
    clear Heqsl.
    induction sl as [|a sl IH]; simpl.
    - lia.
    - destruct a.
      + simpl. lia.
      + simpl. destruct (fold_right Z.mul 1 (map Z.sgn sl)); lia.
      + simpl. destruct (fold_right Z.mul 1 (map Z.sgn sl)); lia.
  }
  assert (Hmul_upper : sum * prods <= INT_MAX) by nia.
  assert (Hmul_lower : INT_MIN <= sum * prods) by nia.
  entailer!.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
    change (sublist 0 0 input_l) with (@nil Z).
    simpl. entailer!.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Proof.
  pre_process.
  match goal with
  | Hprefix : prod_signs_prefix _ _ _ _ |- _ =>
      destruct Hprefix as [_ [Hsum Hprod]]
  end.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; try lia.
    + unfold prod_signs_prefix.
      repeat split; try lia.
      * rewrite Hsum.
        match goal with
        | Hretval : retval = Zabs (Znth i input_l 0) |- _ => rewrite Hretval
        end.
        unfold sum_abs_prefix.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        rewrite map_app, fold_right_app. simpl.
        remember (map Zabs (sublist 0 i input_l)) as xs.
        clear Heqxs.
        induction xs; simpl; lia.
      * rewrite Hprod.
        unfold prod_sgn_prefix.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        rewrite map_app, fold_right_app. simpl.
        remember (Znth i input_l 0) as x eqn:Hx.
        destruct x; cbn [Z.sgn] in *; simpl in *; lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Proof.
  pre_process.
  match goal with
  | Hprefix : prod_signs_prefix _ _ _ _ |- _ =>
      destruct Hprefix as [_ [Hsum Hprod]]
  end.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; try lia.
    + unfold prod_signs_prefix.
      repeat split; try lia.
      * rewrite Hsum.
        match goal with
        | Hretval : retval = Zabs (Znth i input_l 0) |- _ => rewrite Hretval
        end.
        unfold sum_abs_prefix.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        rewrite map_app, fold_right_app. simpl.
        remember (map Zabs (sublist 0 i input_l)) as xs.
        clear Heqxs.
        induction xs; simpl; lia.
      * rewrite Hprod.
        unfold prod_sgn_prefix.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        rewrite map_app, fold_right_app. simpl.
        remember (Znth i input_l 0) as x eqn:Hx.
        destruct x; cbn [Z.sgn] in *; simpl in *; lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Proof.
  pre_process.
  match goal with
  | Hprefix : prod_signs_prefix _ _ _ _ |- _ =>
      destruct Hprefix as [_ [Hsum Hprod]]
  end.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; try lia.
    + unfold prod_signs_prefix.
      repeat split; try lia.
      * rewrite Hsum.
        match goal with
        | Hretval : retval = Zabs (Znth i input_l 0) |- _ => rewrite Hretval
        end.
        unfold sum_abs_prefix.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        rewrite map_app, fold_right_app. simpl.
        remember (map Zabs (sublist 0 i input_l)) as xs.
        clear Heqxs.
        induction xs; simpl; lia.
      * unfold prod_sgn_prefix.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        rewrite map_app, fold_right_app. simpl.
        match goal with
        | Hzero : Znth i input_l 0 = 0 |- _ => rewrite Hzero
        end.
        simpl. lia.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  pre_process.
  match goal with
  | Hprefix : prod_signs_prefix _ _ _ _ |- _ =>
      destruct Hprefix as [_ [Hsum Hprod]]
  end.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold problem_128_spec.
    destruct input_l as [|a t].
    + simpl in *. lia.
    + cbn.
      rewrite Hsum, Hprod.
      unfold sum_abs_prefix, prod_sgn_prefix.
      rewrite (sublist_self (a :: t) arr_size_pre) by lia.
      rewrite (sublist_self (a :: t) arr_size_pre) by lia.
      reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold problem_128_spec.
    destruct input_l as [|a t].
    + reflexivity.
    + simpl in *. lia.
Qed.

Lemma proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Proof.
  pre_process.
  match goal with
  | Hrange : prod_signs_int_range _ |- _ =>
      destruct Hrange as [Helt _]
  end.
  assert (Hcur : INT_MIN < Znth i input_l 0 <= INT_MAX).
  { apply Helt. lia. }
  assert (Hcur_low : INT_MIN < Znth i input_l 0) by lia.
  assert (Hcur_high : Znth i input_l 0 <= INT_MAX) by lia.
  entailer!.
Qed.
