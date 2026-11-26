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
From SimpleC.EE.CAV.verify_20260615_0044138830_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p128_prod_signs.
Local Open Scope sac.

Ltac solve_trivial :=
  pre_process;
  repeat (split_pure_spatial || split_pures);
  try cancel;
  try lia.

Ltac destruct_prod_signs :=
  repeat match goal with
  | H : prod_signs_prefix _ _ _ _ |- _ =>
      unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix in H;
      destruct H as [Hprefix_len [Hprefix_sum Hprefix_prod]]
  | H : prod_signs_int_range _ |- _ =>
      unfold prod_signs_int_range in H;
      destruct H as [Hvalue_range Hsum_range]
  end.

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
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct_prod_signs.
  assert (Hsum_next : sum + retval = sum_abs_prefix (i + 1) input_l).
  {
    subst retval.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite sum_app.
    simpl.
    rewrite Z.add_0_r.
    change (ListLib.sum (map Z.abs (sublist 0 i input_l))) with
      (fold_right Z.add 0 (map Z.abs (sublist 0 i input_l))).
    rewrite Hprefix_sum.
    reflexivity.
  }
  assert (Hbound : 0 <= sum_abs_prefix (i + 1) input_l <= INT_MAX) by (apply Hsum_range; lia).
  destruct Hbound as [Hlo Hhi].
  split.
  - rewrite Hsum_next. exact Hhi.
  - assert (Hmin0 : INT_MIN <= 0) by lia.
    assert (Hsum_nonneg : 0 <= sum + retval) by (rewrite Hsum_next; exact Hlo).
    eapply Z.le_trans; [exact Hmin0 | exact Hsum_nonneg].
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Proof.
  pre_process.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H.
    + first [dump_pre_spatial; lia | lia].
    + first [dump_pre_spatial; lia | lia].
    + first [dump_pre_spatial;
             unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix;
             simpl;
             split;
             [lia | split; reflexivity]
            | unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix;
              simpl;
              split;
              [lia | split; reflexivity]].
    + first [dump_pre_spatial; lia | lia].
    + first [dump_pre_spatial; lia | lia].
    + first [dump_pre_spatial; lia | lia].
    + first [dump_pre_spatial; lia | lia].
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct_prod_signs.
  assert (HlenZ : Zlength input_l = arr_size_pre) by lia.
  assert (Hnext_range : 0 <= i + 1 <= Zlength input_l) by lia.
  assert (Hsum_next : sum + retval = sum_abs_prefix (i + 1) input_l).
  {
    subst retval.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite sum_app.
    simpl.
    rewrite Hprefix_sum.
    rewrite Z.add_0_r.
    change (ListLib.sum (map Z.abs (sublist 0 i input_l))) with
      (fold_right Z.add 0 (map Z.abs (sublist 0 i input_l))).
    reflexivity.
  }
  assert (Hprod_next : - prods = prod_sgn_prefix (i + 1) input_l).
  {
    unfold prod_sgn_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    rewrite Hprefix_prod.
    rewrite Z.sgn_neg by lia.
    rewrite Z.mul_1_r.
    assert (Hneg_fold : forall l : list Z,
              - fold_right Z.mul 1 l = fold_right Z.mul (-1) l).
    {
      induction l as [|a l IH]; simpl.
      - ring.
      - rewrite <- IH. ring.
    }
    apply Hneg_fold.
  }
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      split.
      * exact Hvalue_range.
      * exact Hsum_range.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
      split.
      * lia.
      * split.
        -- exact Hsum_next.
        -- exact Hprod_next.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Hsum_next.
      destruct (Hsum_range (i + 1) Hnext_range) as [Hlo Hhi].
      exact Hlo.
    + dump_pre_spatial.
      rewrite Hsum_next.
      destruct (Hsum_range (i + 1) Hnext_range) as [Hlo Hhi].
      exact Hhi.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct_prod_signs.
  assert (HlenZ : Zlength input_l = arr_size_pre) by lia.
  assert (Hnext_range : 0 <= i + 1 <= Zlength input_l) by lia.
  assert (Hsum_next : sum + retval = sum_abs_prefix (i + 1) input_l).
  {
    subst retval.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite sum_app.
    simpl.
    rewrite Z.add_0_r.
    change (ListLib.sum (map Z.abs (sublist 0 i input_l))) with
      (fold_right Z.add 0 (map Z.abs (sublist 0 i input_l))).
    rewrite Hprefix_sum.
    reflexivity.
  }
  assert (Hprod_next : prods = prod_sgn_prefix (i + 1) input_l).
  {
    unfold prod_sgn_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    rewrite Hprefix_prod.
    rewrite Z.sgn_pos by lia.
    rewrite Z.mul_1_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      split.
      * exact Hvalue_range.
      * exact Hsum_range.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
      split.
      * lia.
      * split.
        -- exact Hsum_next.
        -- exact Hprod_next.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Hsum_next.
      destruct (Hsum_range (i + 1) Hnext_range) as [Hlo Hhi].
      exact Hlo.
    + dump_pre_spatial.
      rewrite Hsum_next.
      destruct (Hsum_range (i + 1) Hnext_range) as [Hlo Hhi].
      exact Hhi.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct_prod_signs.
  assert (HlenZ : Zlength input_l = arr_size_pre) by lia.
  assert (Hnext_range : 0 <= i + 1 <= Zlength input_l) by lia.
  assert (Hsum_next : sum + retval = sum_abs_prefix (i + 1) input_l).
  {
    subst retval.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite sum_app.
    simpl.
    rewrite Z.add_0_r.
    change (ListLib.sum (map Z.abs (sublist 0 i input_l))) with
      (fold_right Z.add 0 (map Z.abs (sublist 0 i input_l))).
    rewrite Hprefix_sum.
    reflexivity.
  }
  assert (Hprod_next : 0 = prod_sgn_prefix (i + 1) input_l).
  {
    unfold prod_sgn_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    rewrite H0.
    simpl.
    assert (Hzero_fold : forall l : list Z, fold_right Z.mul 0 l = 0).
    {
      induction l as [|a l IH]; simpl.
      - reflexivity.
      - rewrite IH. ring.
    }
    symmetry.
    apply Hzero_fold.
  }
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      split.
      * exact Hvalue_range.
      * exact Hsum_range.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
      split.
      * lia.
      * split.
        -- exact Hsum_next.
        -- exact Hprod_next.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct_prod_signs.
  assert (Hnonempty : input_l <> nil).
  {
    intro Hnil.
    subst input_l.
    simpl in Hlen.
    exfalso.
    apply H2.
    symmetry.
    exact Hlen.
  }
  destruct input_l as [|a tl].
  - contradiction.
  - assert (Hi : i = Zlength (a :: tl)) by lia.
    subst i.
    simpl.
    assert (Hsum_full :
              fold_right Z.add 0 (map Z.abs (sublist 0 (Zlength (a :: tl)) (a :: tl))) =
              Zabs a + fold_right Z.add 0 (map Z.abs tl)).
    {
      rewrite sublist_self by lia.
      simpl.
      reflexivity.
    }
    assert (Hprod_full :
              fold_right Z.mul 1 (map Z.sgn (sublist 0 (Zlength (a :: tl)) (a :: tl))) =
              Z.sgn a * fold_right Z.mul 1 (map Z.sgn tl)).
    {
      rewrite sublist_self by lia.
      simpl.
      reflexivity.
    }
    rewrite Hprefix_sum, Hprefix_prod.
    rewrite Hsum_full, Hprod_full.
    split_pure_spatial; [ cancel | dump_pre_spatial; reflexivity ].
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hnil : Zlength input_l = 0) by lia.
  apply Zlength_nil_inv in Hnil.
  subst input_l.
  simpl.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct_prod_signs.
  split.
  - apply Hvalue_range; lia.
  - apply Hvalue_range; lia.
Qed.
