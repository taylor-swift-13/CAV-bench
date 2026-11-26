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
From SimpleC.EE.CAV.verify_20260617_14161120128_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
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
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold list_not_contains.
      simpl.
      tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a 0 n l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold list_not_contains in *.
      intros Hin.
      apply H4.
      rewrite (sublist_split 0 (i + 1) i l) in Hin by lia.
      rewrite in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      * exact Hin.
      * assert (Hsingle : sublist i (i + 1) l = cons (Znth i l 0) nil).
        { apply sublist_single; lia. }
        rewrite Hsingle in Hin.
        simpl in Hin.
        destruct Hin as [Hin | []].
        subst.
        replace (i - 0) with i in H by lia.
        congruence.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil Z).
  split_pure_spatial.
  - cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    rewrite (IntArray.seg_empty retval_3 0 0).
    rewrite (IntArray.seg_empty retval_4 0 0).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 numbers_size_pre).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 numbers_size_pre).
    entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold remove_duplicates_first_loop.
      simpl.
      split; [lia|].
      split; reflexivity.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_2_1 : p026_remove_duplicates_entail_wit_2_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_2_2 : p026_remove_duplicates_entail_wit_2_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_3_1 : p026_remove_duplicates_entail_wit_3_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_3_2 : p026_remove_duplicates_entail_wit_3_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_4_1 : p026_remove_duplicates_entail_wit_4_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_4_2 : p026_remove_duplicates_entail_wit_4_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_5_1 : p026_remove_duplicates_entail_wit_5_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_5_2 : p026_remove_duplicates_entail_wit_5_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_1 : p026_remove_duplicates_entail_wit_6_1.
Proof.
  pre_process.
  Exists has1_l_2.
  Exists (app has2_l_2 (cons (Znth i input_l 0) nil)).
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full numbers numbers_size input_l).
    cancel (IntArray.undef_seg data 0 numbers_size).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size).
    cancel (IntArray.seg has2 0 (has2_size + 1) (app has2_l_2 (cons (Znth i input_l 0) nil))).
    cancel (IntArray.undef_seg has2 (has2_size + 1) numbers_size).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      unfold remove_duplicates_first_loop in *.
      destruct H13 as [Hrange [Hhas1 Hhas2]].
      split; [lia|].
      split; [exact Hhas1|].
      subst.
      simpl.
      rewrite Hhas2.
      unfold duplicate_values.
      fold duplicate_values.
      destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2) as [Hin2|Hnin2].
      * exfalso. unfold list_not_contains in H2. apply H2. exact Hin2.
      * destruct (in_dec Z.eq_dec (Znth i input_l 0) has1_l_2) as [Hin1|Hnin1].
        { reflexivity. }
        { exfalso. unfold list_contains, list_not_contains in *; tauto. }
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_2 : p026_remove_duplicates_entail_wit_6_2.
Proof.
  pre_process.
  Exists (app has1_l_2 (cons (Znth i input_l 0) nil)).
  Exists has2_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full numbers numbers_size input_l).
    cancel (IntArray.undef_seg data 0 numbers_size).
    cancel (IntArray.seg has1 0 (has1_size + 1) (app has1_l_2 (cons (Znth i input_l 0) nil))).
    cancel (IntArray.undef_seg has1 (has1_size + 1) numbers_size).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.undef_seg has2 has2_size numbers_size).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      unfold remove_duplicates_first_loop in *.
      destruct H13 as [Hrange [Hhas1 Hhas2]].
      split; [lia|].
      split.
      * subst. simpl.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has1_l_2) as [Hin1|Hnin1].
        { exfalso. unfold list_not_contains in H0. apply H0. exact Hin1. }
        { reflexivity. }
      * exact Hhas2.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_3 : p026_remove_duplicates_entail_wit_6_3.
Proof.
  pre_process.
  Exists has1_l_2.
  Exists has2_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full numbers numbers_size input_l).
    cancel (IntArray.undef_seg data 0 numbers_size).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.undef_seg has2 has2_size numbers_size).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial.
      unfold remove_duplicates_first_loop in *.
      destruct H12 as [Hrange [Hhas1 Hhas2]].
      split; [lia|].
      split; assumption.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_7 : p026_remove_duplicates_entail_wit_7.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists has1_l_2.
  Exists has2_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full numbers numbers_size input_l).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.undef_seg has2 has2_size numbers_size).
    sep_apply_r_atomic (IntArray.undef_seg_is_seg retval 0 numbers_size).
    + dump_pre_spatial. lia.
    + cancel (IntArray.undef_seg data 0 numbers_size).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      unfold remove_duplicates_second_loop.
      simpl.
      split; [lia|reflexivity].
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_1 : p026_remove_duplicates_entail_wit_8_1.
Proof.
  pre_process.
  Exists (app output_l_2 (cons (Znth i input_l 0) nil)).
  Exists has1_l_2.
  Exists has2_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full numbers numbers_size input_l).
    cancel (IntArray.seg data 0 (output_size + 1) (app output_l_2 (cons (Znth i input_l 0) nil))).
    cancel (IntArray.undef_seg data (output_size + 1) numbers_size).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.undef_seg has2 has2_size numbers_size).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial.
      unfold remove_duplicates_second_loop in *.
      destruct H15 as [Hrange Hout].
      split; [lia|].
      subst.
      simpl.
      destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2) as [Hin|Hnin].
      * exfalso. unfold list_not_contains in H2. apply H2. exact Hin.
      * reflexivity.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_2 : p026_remove_duplicates_entail_wit_8_2.
Proof.
  pre_process.
  Exists output_l_2.
  Exists has1_l_2.
  Exists has2_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full numbers numbers_size input_l).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size numbers_size).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.undef_seg has2 has2_size numbers_size).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial.
      unfold remove_duplicates_second_loop in *.
      destruct H15 as [Hrange Hout].
      split; [lia|assumption].
Qed.
