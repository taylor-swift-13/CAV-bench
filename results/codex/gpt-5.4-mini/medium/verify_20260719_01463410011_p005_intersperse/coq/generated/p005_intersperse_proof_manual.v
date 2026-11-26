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
From SimpleC.EE.CAV.verify_20260719_01463410011_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p005_intersperse.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  assert (Hseg :
    (out_pre + 0 * sizeof (INT)) # Int |-> Znth 0 l 0 **
    (IntArray.undef_seg out_pre 1 (2 * numbers_size_pre - 1) **
     IntArray.full numbers_pre numbers_size_pre l)
    |-- IntArray.full numbers_pre numbers_size_pre l **
        (IntArray.seg_shape out_pre 0 (0 + 1) **
         IntArray.undef_seg out_pre (0 + 1) (2 * numbers_size_pre - 1))).
  {
    sep_apply (IntArray.seg_shape_single out_pre 0 (Znth 0 l 0)).
    replace (0 + 1) with 1 by lia.
    entailer!.
  }
  split_pure_spatial.
  - apply Hseg.
  - entailer!.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = numbers_size_pre) by lia.
  assert (Hk : k = (2 * numbers_size_pre) - 1) by lia.
  subst i k.
  rewrite IntArray.undef_seg_empty.
  assert (Hshape_full : forall x m,
    IntArray.seg_shape x 0 (Z.of_nat m)
    |-- EX l : list Z, “ Zlength l = Z.of_nat m ” && IntArray.full x (Z.of_nat m) l).
  {
    intros x m.
    revert x.
    induction m as [|m IH]; intros x.
    - rewrite IntArray.seg_shape_empty.
      Exists nil.
      rewrite IntArray.full_empty.
      entailer!.
    - 
      replace (Z.of_nat (S m)) with (Z.of_nat m + 1) by lia.
      rewrite (IntArray.seg_shape_unfold x 0 (Z.of_nat m + 1)) by lia.
      Intros a.
      rewrite (IntArray.seg_shape_0_shift x 1 (Z.of_nat m + 1)).
      replace (Z.of_nat m + 1 - 1) with (Z.of_nat m) by lia.
      replace (x + 1 * sizeof(INT)) with (x + sizeof(INT)) by lia.
      sep_apply (IH (x + sizeof(INT))).
      Intros ltail.
      Exists (a :: ltail).
      split_pure_spatial.
      + sep_apply (IntArray.seg_single x 0 a).
      sep_apply (IntArray.seg_to_full x 0 1 (a :: nil)).
        replace (x + 0 * sizeof (INT)) with x by lia.
        replace (1 - 0) with 1 by lia.
        replace (x + 1 * sizeof (INT)) with (x + sizeof(INT)) by lia.
        replace (Z.of_nat m + 1 - 1) with (Z.of_nat m) by lia.
        sep_apply (IntArray.full_merge_to_full x 1 (Z.of_nat m + 1) (a :: nil) ltail); try lia.
        cancel.
      + simpl. lia.
  }
  replace (2 * numbers_size_pre - 1) with
      (Z.of_nat (Z.to_nat (2 * numbers_size_pre - 1))) by (rewrite Z2Nat.id; lia).
  sep_apply (Hshape_full out_pre (Z.to_nat (2 * numbers_size_pre - 1))).
  Intros outl.
  Exists outl.
  cancel.
Qed.
