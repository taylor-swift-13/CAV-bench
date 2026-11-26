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
From SimpleC.EE.CAV.verify_20260622_17564529333_p009_rolling_max Require Import p009_rolling_max_goal.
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
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre out_size_pre).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg out_pre 0 out_size_pre).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. simpl. reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  Exists (out_l_2 ++ (max :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg out0 0 (i + 1) (out_l_2 ++ (max :: nil))).
    cancel (IntArray.undef_seg out0 (i + 1) numbers_size0).
    cancel (IntArray.full numbers0 numbers_size0 lv).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      rewrite sublist_split with (mid := i) by lia.
      rewrite sublist_single with (d := 0) by lia.
      cbn. rewrite H5. rewrite Z.max_l; [reflexivity|lia].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H6. lia.
    + dump_pre_spatial.
      rewrite sublist_split with (mid := i) by lia.
      rewrite sublist_single with (d := 0) by lia.
      cbn. rewrite H7, H5. reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  Exists (out_l_2 ++ (Znth i lv 0 :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg out0 0 (i + 1) (out_l_2 ++ (Znth i lv 0 :: nil))).
    cancel (IntArray.undef_seg out0 (i + 1) numbers_size0).
    cancel (IntArray.full numbers0 numbers_size0 lv).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      rewrite sublist_split with (mid := i) by lia.
      rewrite sublist_single with (d := 0) by lia.
      cbn. rewrite H5. rewrite Z.max_r by lia. reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H6. lia.
    + dump_pre_spatial.
      rewrite sublist_split with (mid := i) by lia.
      rewrite sublist_single with (d := 0) by lia.
      cbn. rewrite H7, H5. reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof. Admitted.
