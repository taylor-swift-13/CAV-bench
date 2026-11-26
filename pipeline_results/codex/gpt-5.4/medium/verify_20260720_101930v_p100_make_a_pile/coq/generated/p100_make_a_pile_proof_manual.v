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
From SimpleC.EE.CAV.verify_20260720_101930v_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p100_make_a_pile_safety_wit_1 : p100_make_a_pile_safety_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_2 : p100_make_a_pile_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_5 : p100_make_a_pile_safety_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> n_pre).
  - entailer!.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  Exists (l1_2 ++ (n_pre + 2 * i) :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (l1_2 ++ (n_pre + 2 * i) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n_pre).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n_pre).
  - entailer!.
    + intros k Hk.
      assert (Hsplit : k < i \/ k = i) by lia.
      destruct Hsplit as [Hlt | Heq].
      * rewrite app_Znth1.
        2: { rewrite H5. lia. }
        apply H6. lia.
      * subst k.
        rewrite app_Znth2.
        2: { rewrite H5. lia. }
        rewrite H5.
        replace (i - i) with 0 by lia.
        reflexivity.
    + rewrite Zlength_app.
      simpl.
      rewrite H5.
      reflexivity.
Qed.

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i_2 = n_pre) by lia.
  subst i_2.
  Exists data_2.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n_pre l1).
  replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
  replace (n_pre - 0) with n_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full data_2 n_pre l1).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n_pre).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. intros i Hi0. apply H7. lia.
Qed.

Lemma proof_of_p100_make_a_pile_partial_solve_wit_1 : p100_make_a_pile_partial_solve_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p100_make_a_pile_partial_solve_wit_2_pure : p100_make_a_pile_partial_solve_wit_2_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_p100_make_a_pile_partial_solve_wit_2 : p100_make_a_pile_partial_solve_wit_2.
Proof.
  intros H.
  exact H.
Qed.

Lemma proof_of_p100_make_a_pile_partial_solve_wit_3 : p100_make_a_pile_partial_solve_wit_3.
Proof.
  pre_process.
  sep_apply (IntArray.undef_seg_single data i).
  split_pure_spatial.
  - cancel (((data + (i * sizeof (INT)))) # Int |->_).
    cancel (IntArray.undef_seg data (i + 1) n_pre).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n_pre).
    cancel (IntArray.seg data 0 i l1).
  - split_pures; dump_pre_spatial; lia.
Qed.
