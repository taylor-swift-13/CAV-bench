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
From SimpleC.EE.CAV.verify_20260710_02240021714_p128_prod_signs Require Import p128_prod_signs_goal.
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
  repeat match goal with
  | H : prod_signs_int_range _ |- _ => destruct H as [Helt Hsum_bound]
  | H : prod_signs_prefix _ _ _ _ |- _ => destruct H as [Hi_range [Hsum_eq Hprods_eq]]
  | H : current = _ |- _ => subst current
  | H : mag = _ |- _ => subst mag
  end.
  assert (Hsum_next_eq : sum_abs_prefix (i + 1) input_l = sum + Z.abs (Znth i input_l 0)).
  {
    rewrite Hsum_eq.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    assert (Hadd_acc : forall xs v, fold_right Z.add v xs = fold_right Z.add 0 xs + v).
    {
      intros xs v.
      induction xs as [|a xs IH]; simpl; lia.
    }
    rewrite Hadd_acc.
    lia.
  }
  assert (Hsum_next_bound : 0 <= sum + Z.abs (Znth i input_l 0) <= INT_MAX).
  {
    specialize (Hsum_bound (i + 1)).
    assert (Hi1 : 0 <= i + 1 <= Zlength input_l) by lia.
    specialize (Hsum_bound Hi1).
    rewrite Hsum_next_eq in Hsum_bound.
    exact Hsum_bound.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_15 : p128_prod_signs_safety_wit_15.
Proof.
  pre_process.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  pre_process.
  assert (Hprefix0 : prod_signs_prefix 0 input_l 0 1).
  {
    unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
    repeat rewrite Zsublist_nil by lia.
    simpl.
    split; [lia | split; reflexivity].
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - repeat split_pures.
    all: try solve [dump_pre_spatial; try assumption; try lia].
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_3 : p128_prod_signs_entail_wit_3.
Proof.
  pre_process.
  pose proof H4 as Hrange.
  repeat match goal with
  | H : retval = _ |- _ => subst retval
  | H : current = _ |- _ => subst current
  end.
  destruct Hrange as [Helt Hsum_bound].
  assert (Hcur_range : INT_MIN < Znth i input_l 0 <= INT_MAX).
  {
    apply Helt.
    lia.
  }
  assert (Habs_nonneg : 0 <= Z.abs (Znth i input_l 0)).
  {
    apply Z.abs_nonneg.
  }
  assert (Habs_le : Z.abs (Znth i input_l 0) <= INT_MAX).
  {
    destruct (Z.abs_spec (Znth i input_l 0)) as [[Hnonneg Hz] | [Hneg Hz]].
    - rewrite Hz; lia.
    - rewrite Hz; lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - repeat split_pures.
    all: try solve [dump_pre_spatial; try assumption; try lia].
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_4_1 : p128_prod_signs_entail_wit_4_1.
Proof.
  pre_process.
  pose proof H5 as Hrange.
  repeat match goal with
  | H : prod_signs_prefix _ _ _ _ |- _ => destruct H as [Hi_range [Hsum_eq Hprods_eq]]
  | H : current = _ |- _ => subst current
  | H : mag = _ |- _ => subst mag
  end.
  destruct Hrange as [Helt Hsum_bound].
  assert (Hsum_next_eq : sum_abs_prefix (i + 1) input_l = sum + Z.abs (Znth i input_l 0)).
  {
    rewrite Hsum_eq.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    assert (Hadd_acc : forall xs v, fold_right Z.add v xs = fold_right Z.add 0 xs + v).
    {
      intros xs v.
      induction xs as [|a xs IH]; simpl; lia.
    }
    rewrite Hadd_acc.
    lia.
  }
  assert (Hsum_next_bound : 0 <= sum + Z.abs (Znth i input_l 0) <= INT_MAX).
  {
    specialize (Hsum_bound (i + 1)).
    assert (Hi1 : 0 <= i + 1 <= Zlength input_l) by lia.
    specialize (Hsum_bound Hi1).
    rewrite Hsum_next_eq in Hsum_bound.
    exact Hsum_bound.
  }
  assert (Hprod_next_eq : prod_sgn_prefix (i + 1) input_l = - prods).
  {
    rewrite Hprods_eq.
    unfold prod_sgn_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    rewrite Z.sgn_neg by lia.
    assert (Hmul_neg : forall xs, fold_right Z.mul (-1) xs = - fold_right Z.mul 1 xs).
    {
      intros xs.
      induction xs as [|a xs IH]; simpl; nia.
    }
    rewrite Hmul_neg.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - repeat split_pures.
    all: try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    unfold prod_signs_prefix.
    split; [lia | split].
    + rewrite Hsum_next_eq. reflexivity.
    + rewrite Hprod_next_eq. reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_4_2 : p128_prod_signs_entail_wit_4_2.
Proof.
  pre_process.
  pose proof H5 as Hrange.
  repeat match goal with
  | H : prod_signs_prefix _ _ _ _ |- _ => destruct H as [Hi_range [Hsum_eq Hprods_eq]]
  | H : current = _ |- _ => subst current
  | H : mag = _ |- _ => subst mag
  end.
  destruct Hrange as [Helt Hsum_bound].
  assert (Hsum_next_eq : sum_abs_prefix (i + 1) input_l = sum + Z.abs (Znth i input_l 0)).
  {
    rewrite Hsum_eq.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    assert (Hadd_acc : forall xs v, fold_right Z.add v xs = fold_right Z.add 0 xs + v).
    {
      intros xs v.
      induction xs as [|a xs IH]; simpl; lia.
    }
    rewrite Hadd_acc.
    lia.
  }
  assert (Hsum_next_bound : 0 <= sum + Z.abs (Znth i input_l 0) <= INT_MAX).
  {
    specialize (Hsum_bound (i + 1)).
    assert (Hi1 : 0 <= i + 1 <= Zlength input_l) by lia.
    specialize (Hsum_bound Hi1).
    rewrite Hsum_next_eq in Hsum_bound.
    exact Hsum_bound.
  }
  assert (Hprod_next_eq : prod_sgn_prefix (i + 1) input_l = prods).
  {
    rewrite Hprods_eq.
    unfold prod_sgn_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    rewrite Z.sgn_pos by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - repeat split_pures.
    all: try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    unfold prod_signs_prefix.
    split; [lia | split].
    + rewrite Hsum_next_eq. reflexivity.
    + rewrite Hprod_next_eq. reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_4_3 : p128_prod_signs_entail_wit_4_3.
Proof.
  pre_process.
  pose proof H5 as Hrange.
  repeat match goal with
  | H : prod_signs_prefix _ _ _ _ |- _ => destruct H as [Hi_range [Hsum_eq Hprods_eq]]
  | H : current = _ |- _ => subst current
  | H : mag = _ |- _ => subst mag
  end.
  destruct Hrange as [Helt Hsum_bound].
  assert (Hsum_next_eq : sum_abs_prefix (i + 1) input_l = sum + Z.abs (Znth i input_l 0)).
  {
    rewrite Hsum_eq.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    assert (Hadd_acc : forall xs v, fold_right Z.add v xs = fold_right Z.add 0 xs + v).
    {
      intros xs v.
      induction xs as [|a xs IH]; simpl; lia.
    }
    rewrite Hadd_acc.
    lia.
  }
  assert (Hsum_next_bound : 0 <= sum + Z.abs (Znth i input_l 0) <= INT_MAX).
  {
    specialize (Hsum_bound (i + 1)).
    assert (Hi1 : 0 <= i + 1 <= Zlength input_l) by lia.
    specialize (Hsum_bound Hi1).
    rewrite Hsum_next_eq in Hsum_bound.
    exact Hsum_bound.
  }
  assert (Hprod_next_eq : prod_sgn_prefix (i + 1) input_l = 0).
  {
    unfold prod_sgn_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    simpl.
    assert (Hsgn0 : Z.sgn (Znth i input_l 0) = 0).
    {
      apply Z.sgn_null.
      lia.
    }
    rewrite Hsgn0.
    assert (Hmul_zero : forall xs, fold_right Z.mul 0 xs = 0).
    {
      intros xs.
      induction xs as [|a xs IH]; simpl; nia.
    }
    rewrite Hmul_zero.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - repeat split_pures.
    all: try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    unfold prod_signs_prefix.
    split; [lia | split].
    + replace (sum + Zabs 0) with (sum + Zabs (Znth i input_l 0)).
      2:{
        rewrite <- H12.
        reflexivity.
      }
      rewrite Hsum_next_eq;
      reflexivity.
    + rewrite Hprod_next_eq. reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  pre_process.
  repeat match goal with
  | H : prod_signs_prefix _ _ _ _ |- _ => destruct H as [Hi_range [Hsum_eq Hprods_eq]]
  end.
  assert (Hi_eq : i = Zlength input_l) by lia.
  assert (Hsum_full : sum = fold_right Z.add 0 (map Z.abs input_l)).
  {
    rewrite Hsum_eq.
    unfold sum_abs_prefix.
    replace (sublist 0 i input_l) with input_l.
    - reflexivity.
    - rewrite Hi_eq.
      symmetry.
      apply sublist_self.
      reflexivity.
  }
  assert (Hprod_full : prods = fold_right Z.mul 1 (map Z.sgn input_l)).
  {
    rewrite Hprods_eq.
    unfold prod_sgn_prefix.
    replace (sublist 0 i input_l) with input_l.
    - reflexivity.
    - rewrite Hi_eq.
      symmetry.
      apply sublist_self.
      reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    destruct input_l as [|a l'].
    + exfalso.
      rewrite Zlength_nil in H2.
      lia.
    + simpl.
      rewrite Hsum_full, Hprod_full.
      reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    destruct input_l as [|a l'].
    + simpl. reflexivity.
    + exfalso.
      assert (Hlen_pos : 0 < Zlength (a :: l')).
      {
        rewrite Zlength_cons.
        pose proof (Zlength_nonneg l') as Hnonneg.
        lia.
      }
      rewrite <- H2 in Hlen_pos.
      rewrite H in Hlen_pos.
      lia.
Qed.

Lemma proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Proof.
  pre_process.
  repeat match goal with
  | H : prod_signs_int_range _ |- _ => destruct H as [Helt Hsum_bound]
  | H : current = _ |- _ => subst current
  end.
  assert (Hcur_range : INT_MIN < Znth i input_l 0 <= INT_MAX).
  {
    apply Helt.
    lia.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.
