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
From SimpleC.EE.CAV.verify_20260611_150552v_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p026_remove_duplicates.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  change (sublist 0 0 l) with (@nil Z).
  split_pure_spatial.
  - cancel (IntArray.full a_pre n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold contains_spec.
      right.
      split.
      * reflexivity.
      * simpl. tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full a_pre n_pre l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hneq : Znth i l 0 <> x_pre,
        Hc : contains_spec x_pre (sublist 0 i l) 0 |- _ =>
          unfold contains_spec in Hc |- *;
          destruct Hc as [[Hret Hin] | [Hret Hnotin]]
      end.
      * lia.
      * right.
        split.
        { reflexivity. }
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        simpl.
        intro Hin'.
        apply in_app_or in Hin'.
        destruct Hin' as [Hin' | [Hin' | Hin']].
        { apply Hnotin. exact Hin'. }
        { subst. contradiction. }
        { contradiction. }
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a_pre n_pre l).
  - match goal with
    | Hc : contains_spec x_pre (sublist 0 i l) 0 |- _ =>
        unfold contains_spec in Hc |- *;
        destruct Hc as [[Hret Hin] | [Hret Hnotin]]
    end.
    + lia.
    + right.
      split.
      * reflexivity.
      * assert (Hi : i = n_pre) by lia.
        subst i.
        rewrite (sublist_self l n_pre) in Hnotin by exact (eq_sym Hlen).
        exact Hnotin.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a_pre n_pre l).
  - left.
    split.
    + reflexivity.
    + rewrite <- (sublist_self l n_pre) by exact (eq_sym Hlen).
      rewrite (sublist_split 0 n_pre (i + 1) l) by lia.
      apply in_or_app.
      left.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      apply in_or_app.
      right.
      simpl.
      left.
      exact H.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 numbers_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
  change (repeat_Z 0 0) with (@nil Z).
  change (IntArray.full retval_2 0 (@nil Z)) with (IntArray.seg retval_2 0 0 (@nil Z)).
  change (IntArray.full retval_3 0 (@nil Z)) with (IntArray.seg retval_3 0 0 (@nil Z)).
  rewrite (IntArray.seg_empty retval_2 0 0).
  rewrite (IntArray.seg_empty retval_3 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_3 0 numbers_size_pre).
    cancel (IntArray.undef_seg retval_2 0 numbers_size_pre).
    cancel (&(retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> 0).
    cancel (&(retval # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_2 : p026_remove_duplicates_entail_wit_2.
Proof.
  pre_process.
  rewrite repeat_Z_tail by lia.
  split_pure_spatial.
  - cancel (&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> 0).
    cancel (&(out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input).
    cancel (IntArray.full has1 (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (IntArray.undef_seg has1 (i + 1) numbers_size_pre).
    cancel (IntArray.full has2 (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (IntArray.undef_seg has2 (i + 1) numbers_size_pre).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_3 : p026_remove_duplicates_entail_wit_3.
Proof.
  pre_process.
  Exists (repeat_Z 0 numbers_size_pre) (repeat_Z 0 numbers_size_pre).
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  rewrite IntArray.undef_seg_empty.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel (&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> 0).
    cancel (&(out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input).
    cancel (IntArray.full has1 numbers_size_pre (repeat_Z 0 numbers_size_pre)).
    cancel (IntArray.full has2 numbers_size_pre (repeat_Z 0 numbers_size_pre)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros v Hv.
      rewrite H6 in Hv.
      change (sublist 0 0 (repeat_Z 0 numbers_size_pre)) with (@nil Z) in Hv.
      change (sublist 0 0 input) with (@nil Z).
      simpl in Hv |- *.
      lia.
    + dump_pre_spatial.
      intros v Hv.
      rewrite H6 in |- *.
      change (sublist 0 0 input) with (@nil Z) in Hv.
      change (sublist 0 0 (repeat_Z 0 numbers_size_pre)) with (@nil Z).
      simpl in Hv |- *.
      lia.
    + dump_pre_spatial.
      intros v Hv.
      rewrite H7 in Hv.
      change (sublist 0 0 (repeat_Z 0 numbers_size_pre)) with (@nil Z) in Hv.
      change (sublist 0 0 input) with (@nil Z).
      simpl in Hv |- *.
      lia.
    + dump_pre_spatial.
      intros v Hv.
      rewrite H7 in |- *.
      change (sublist 0 0 input) with (@nil Z) in Hv.
      change (sublist 0 0 (repeat_Z 0 numbers_size_pre)) with (@nil Z).
      simpl in Hv |- *.
      lia.
Qed.
