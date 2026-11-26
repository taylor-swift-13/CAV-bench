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
From SimpleC.EE.CAV.proof_20260625_00003423264_p088_sort_array Require Import p088_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p088_sort_array.
Local Open Scope sac.

Lemma proof_of_p088_sort_array_safety_wit_6 : p088_sort_array_safety_wit_6.
Proof.
  pre_process.
  destruct H10 as [Hrange Hsum].
  split_pures.
  - dump_pre_spatial.
    rewrite H8.
    apply Hsum.
    rewrite <- H8.
    lia.
  - dump_pre_spatial.
    assert (H0idx : 0 <= 0 < Zlength input_l) by (rewrite <- H8; lia).
    pose proof (Hrange 0 H0idx) as Hz0.
    assert (Hlastidx : 0 <= array_size_pre - 1 < Zlength input_l) by (rewrite <- H8; lia).
    pose proof (Hrange (array_size_pre - 1) Hlastidx) as Hzlast.
    lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_1 : p088_sort_array_entail_wit_1.
Proof.
  pre_process.
  sep_apply IntArray.undef_full_to_undef_seg.
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. unfold copy_prefix, copy_prefix_nat. simpl. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_2 : p088_sort_array_entail_wit_2.
Proof. Admitted.

Lemma proof_of_p088_sort_array_entail_wit_3 : p088_sort_array_entail_wit_3.
Proof. Admitted.

Lemma proof_of_p088_sort_array_entail_wit_4 : p088_sort_array_entail_wit_4.
Proof. Admitted.

Lemma proof_of_p088_sort_array_entail_wit_5 : p088_sort_array_entail_wit_5.
Proof. Admitted.

Lemma proof_of_p088_sort_array_return_wit_1 : p088_sort_array_return_wit_1.
Proof. Admitted.

Lemma proof_of_p088_sort_array_return_wit_2 : p088_sort_array_return_wit_2.
Proof. Admitted.

Lemma proof_of_p088_sort_array_return_wit_3 : p088_sort_array_return_wit_3.
Proof. Admitted.
