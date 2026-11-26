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
From SimpleC.EE.CAV.verify_20260617_20551222862_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  subst numbers_pre numbers_size_pre out_pre out_size_pre.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out0 out_size0).
  Exists (@nil Z).
  change (sublist 0 0 lv) with (@nil Z).
  rewrite (IntArray.seg_empty out0 0 0).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    assert (Hspec0 : problem_9_spec nil nil).
    {
      unfold problem_9_spec.
      simpl.
      split.
      - reflexivity.
      - intros j Hj. destruct Hj as [Hj0 Hj1]. cbn in Hj0, Hj1. exfalso. lia.
    }
    dump_pre_spatial.
    exact Hspec0.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.seg out0 0 i out_prefix_2).
    cancel (IntArray.undef_seg out0 i out_size0).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    assert (Hsubl :
      sublist 0 (i + 1) lv = sublist 0 i lv ++ Znth i lv 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      reflexivity.
    }
    assert (Happend_max :
      forall pref m x,
        running_max_val m (pref ++ x :: nil) =
        Z.max (running_max_val m pref) x).
    {
      induction pref as [| a pref IH]; intros m x; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    rewrite Hsubl.
    rewrite Happend_max.
    repeat match goal with
    | H : max = _ |- _ => rewrite H
    | H : _ = max |- _ => rewrite <- H
    end.
    lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.seg out0 0 i out_prefix_2).
    cancel (IntArray.undef_seg out0 i out_size0).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    assert (Hsubl :
      sublist 0 (i + 1) lv = sublist 0 i lv ++ Znth i lv 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      reflexivity.
    }
    assert (Happend_max :
      forall pref m x,
        running_max_val m (pref ++ x :: nil) =
        Z.max (running_max_val m pref) x).
    {
      induction pref as [| a pref IH]; intros m x; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    rewrite Hsubl.
    rewrite Happend_max.
    repeat match goal with
    | H : max = _ |- _ => rewrite H
    | H : _ = max |- _ => rewrite <- H
    end.
    lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_3 : p009_rolling_max_entail_wit_3.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    auto.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_4 : p009_rolling_max_entail_wit_4.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ max :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.seg out0 0 (i + 1) (out_prefix_2 ++ max :: nil)).
    cancel (IntArray.undef_seg out0 (i + 1) out_size0).
  - split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  Exists out_prefix.
  assert (Hself : sublist 0 numbers_size0 lv = lv).
  {
    rewrite <- Hlen.
    apply sublist_self.
  }
  rewrite Hself in *.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out0 0 out_size0 out_prefix).
  2: { lia. }
  replace (out0 + 0 * sizeof (INT)) with out0 by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.full out0 out_size0 out_prefix).
  - split_pures; dump_pre_spatial; auto.
Qed.
