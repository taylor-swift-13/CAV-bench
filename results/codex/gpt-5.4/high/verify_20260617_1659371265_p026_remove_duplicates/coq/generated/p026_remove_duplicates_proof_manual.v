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
From SimpleC.EE.CAV.verify_20260617_1659371265_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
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
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold list_not_contains, list_contains.
      rewrite Zsublist_nil by lia.
      simpl. tauto.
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
      unfold list_not_contains, list_contains in *.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      intro Hin.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | [Heq | []]].
      * apply H6. exact Hin.
      * subst.
        replace (i - 0) with i in H by lia.
        contradiction.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Hi : i = n_pre) by lia.
      rewrite Hi in H5.
      rewrite H2 in H5.
      rewrite sublist_self in H5 by lia.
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
      rewrite <- H.
      replace (i - 0) with i by lia.
      unfold Znth.
      apply nth_In.
      assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat).
      { replace (S (Z.to_nat i)) with (Z.to_nat (i + 1)).
        2: { rewrite Z2Nat.inj_add by lia. simpl. lia. }
        assert (Hlen_nat : length l = Z.to_nat (Zlength l)).
        { rewrite Zlength_correct.
          rewrite Nat2Z.id.
          reflexivity. }
        rewrite Hlen_nat.
        apply Z2Nat.inj_le; lia. }
      exact Hle_nat.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z). Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 numbers_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_3 0 0).
  rewrite (IntArray.seg_empty retval_4 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_4 0 numbers_size_pre).
    cancel (IntArray.undef_seg retval_3 0 numbers_size_pre).
    cancel (IntArray.undef_full retval_2 numbers_size_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
  - repeat (split_pures; try (dump_pre_spatial; try lia; try reflexivity; try assumption)).
    split.
    + lia.
    + split.
      * rewrite Zsublist_nil by lia. reflexivity.
      * rewrite Zsublist_nil by lia. reflexivity.
Qed.
