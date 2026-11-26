Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_16094923971_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  Exists (cons (Znth 0 l 0) nil).
  entailer!.
  sep_apply (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
  entailer!.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_3 : p005_intersperse_entail_wit_3.
Proof.
  pre_process.
  Exists (app outl_2 (cons delimeter_pre nil)).
  rewrite Zlength_app.
  simpl.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.seg out_pre 0 (k + 1) (app outl_2 (cons delimeter_pre nil))).
    cancel (IntArray.undef_seg out_pre (k + 1) ((2 * numbers_size_pre) - 1)).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. change (((2 * numbers_size_pre) - 1) < 2147483647). exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. change (k + 1 = 2 * i). lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_nil. simpl. lia.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_4 : p005_intersperse_entail_wit_4.
Proof.
  pre_process.
  Exists (app outl_2 (cons (Znth i l 0) nil)).
  rewrite Zlength_app.
  simpl.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.seg out_pre 0 (k + 1) (app outl_2 (cons (Znth i l 0) nil))).
    cancel (IntArray.undef_seg out_pre (k + 1) ((2 * numbers_size_pre) - 1)).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. change (((2 * numbers_size_pre) - 1) < 2147483647). exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. change (k + 1 = ((2 * (i + 1)) - 1)). lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_nil. simpl. lia.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  assert (i = numbers_size_pre) by lia.
  subst i.
  assert (k = ((2 * numbers_size_pre) - 1)) by lia.
  subst k.
  Exists outl_2.
  rewrite (IntArray.undef_seg_empty out_pre ((2 * numbers_size_pre) - 1)).
  sep_apply (IntArray.seg_to_full out_pre 0 ((2 * numbers_size_pre) - 1) outl_2).
  replace (out_pre + 0 * sizeof (INT)) with out_pre by lia.
  rewrite Z.sub_0_r.
  entailer!.
Qed.
