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
From SimpleC.EE.CAV.verify_20260614_10085728867_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  split_pure_spatial.
  - entailer!.
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_eq.
    lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  split_pure_spatial.
  - entailer!.
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_neq.
    lia.
Qed.

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - match goal with
    | H : compare_int_range game_l guess_l |- _ =>
        pose proof (H i) as Hrng;
        replace (Zlength game_l) with n in Hrng by lia
    end.
    entailer!.
  - match goal with
    | H : compare_int_range game_l guess_l |- _ =>
        pose proof (H i) as Hrng;
        replace (Zlength game_l) with n in Hrng by lia
    end.
    entailer!.
Qed.

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 guess_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 guess_size_pre).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel.
  - entailer!.
Qed.

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures.
  - match goal with
    | H : compare_int_range game_l guess_l |- _ =>
        pose proof (H i) as Hrng;
        replace (Zlength game_l) with n in Hrng by lia
    end.
    entailer!.
  - match goal with
    | H : compare_int_range game_l guess_l |- _ =>
        pose proof (H i) as Hrng;
        replace (Zlength game_l) with n in Hrng by lia
    end.
    entailer!.
Qed.

Lemma proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Proof.
  pre_process.
  Exists (app output_l_2 (cons retval nil)).
  entailer!.
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hk_i | Hk_ne].
    + subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength output_l_2) with 0 by lia.
      rewrite Znth0_cons.
      match goal with
      | H : retval = _ |- _ => rewrite H; reflexivity
      end.
    + rewrite app_Znth1 by lia.
      match goal with
      | H : forall k, 0 <= k < i -> _ = _ |- _ => apply H; lia
      end.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2 n data_2.
  assert (Hi_n : i = n) by lia.
  subst i.
  replace (Zlength output_l_2) with n by lia.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n output_l_2).
  replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
  replace (n - 0) with n by lia.
  split_pure_spatial.
  - cancel (IntArray.full data_2 n output_l_2).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel.
  - entailer!.
    unfold problem_152_spec.
    split; [lia|split;[lia|intros k Hk; apply H13; lia]].
Qed.
