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
From SimpleC.EE.CAV.verify_20260616_01181430442_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p058_common.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold list_not_contains.
      change (sublist 0 0 l) with (@nil Z).
      simpl.
      tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold list_not_contains in *.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      intro Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      * apply H6. exact Hin.
      * simpl in Hin.
        destruct Hin as [Heq | []].
        exfalso.
        apply H.
        replace (i - 0) with i by lia.
        exact Heq.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hi : i = n_pre) by lia.
      subst i.
      rewrite (sublist_self l n_pre) in H5 by exact H2.
      exact H5.
    + dump_pre_spatial. exact H2.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold list_contains.
      replace (i - 0) with i in H by lia.
      rewrite <- (sublist_self l n_pre) by exact H3.
      rewrite (sublist_split 0 n_pre (i + 1) l) by lia.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      apply in_or_app.
      left.
      apply in_or_app.
      right.
      simpl.
      left.
      exact H.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l1_size_pre).
  change (Zlength (@nil Z)) with 0.
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 l1_size_pre).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.full l2_pre l2_size_pre input_l2).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p058_common_entail_wit_3_1 : p058_common_entail_wit_3_1.
Proof.
  pre_process.
  Right.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.full l2_pre l2_size_pre input_l2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try exact H; try exact H0.
Qed.

Lemma proof_of_p058_common_entail_wit_3_2 : p058_common_entail_wit_3_2.
Proof.
  pre_process.
  Left.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.full l2_pre l2_size_pre input_l2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try exact H; try exact H0.
Qed.
