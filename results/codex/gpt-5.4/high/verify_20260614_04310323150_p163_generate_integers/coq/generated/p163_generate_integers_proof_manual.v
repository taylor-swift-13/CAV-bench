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
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260614_04310323150_p163_generate_integers Require Import p163_generate_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p163_generate_integers.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Lemma proof_of_p163_generate_integers_safety_wit_16 : p163_generate_integers_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hbounds : generate_bounds _ _ _ _ |- _ =>
        unfold generate_bounds in Hbounds
    end.
    change INT_MAX with Int.max_signed.
    change Int.max_signed with 2147483647.
    lia.
  - dump_pre_spatial.
    match goal with
    | Hbounds : generate_bounds _ _ _ _ |- _ =>
        unfold generate_bounds in Hbounds
    end.
    change INT_MIN with Int.min_signed.
    change Int.min_signed with (-2147483648).
    lia.
Qed.

Lemma proof_of_p163_generate_integers_safety_wit_17 : p163_generate_integers_safety_wit_17.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hbounds : generate_bounds _ _ _ _ |- _ =>
        unfold generate_bounds in Hbounds
    end.
    change INT_MAX with Int.max_signed.
    change Int.max_signed with 2147483647.
    lia.
  - dump_pre_spatial.
    match goal with
    | Hbounds : generate_bounds _ _ _ _ |- _ =>
        unfold generate_bounds in Hbounds
    end.
    change INT_MIN with Int.min_signed.
    change Int.min_signed with (-2147483648).
    lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists 0.
  Exists retval_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 10).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 10).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      subst.
      unfold generate_bounds.
      split.
      * rewrite Z.min_l by lia. reflexivity.
      * rewrite Z.max_r by lia. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold generate_prefix, generate_prefix_list, digit_candidates.
      split.
      * lia.
      * assert (forall d : Z, andb (Z.leb a_pre d) (Z.ltb d a_pre) = false) as Hempty.
        {
          intro d.
          destruct (Z.leb a_pre d) eqn:Hle;
            destruct (Z.ltb d a_pre) eqn:Hlt; simpl; auto.
          apply Z.leb_le in Hle.
          apply Z.ltb_lt in Hlt.
          lia.
        }
        simpl.
        rewrite (Hempty 2), (Hempty 4), (Hempty 6), (Hempty 8).
        reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_1_2 : p163_generate_integers_entail_wit_1_2.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists 0.
  Exists retval_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 10).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 10).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      subst.
      unfold generate_bounds.
      split.
      * rewrite Z.min_r by lia. reflexivity.
      * rewrite Z.max_l by lia. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold generate_prefix, generate_prefix_list, digit_candidates.
      split.
      * lia.
      * assert (forall d : Z, andb (Z.leb b_pre d) (Z.ltb d b_pre) = false) as Hempty.
        {
          intro d.
          destruct (Z.leb b_pre d) eqn:Hle;
            destruct (Z.ltb d b_pre) eqn:Hlt; simpl; auto.
          apply Z.leb_le in Hle.
          apply Z.ltb_lt in Hlt.
          lia.
        }
        simpl.
        rewrite (Hempty 2), (Hempty 4), (Hempty 6), (Hempty 8).
        reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2 : p163_generate_integers_entail_wit_2.
Proof.
  pre_process.
  Exists out_data_2.
  Exists output_l_2.
  subst data.
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial; lia || assumption.
Qed.
