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
From SimpleC.EE.CAV.verify_20260618_1057208045_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hstep :
    num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    subst num.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    replace (sublist i (i + 1) l) with (Znth i l 0 :: nil).
    - simpl. lia.
    - symmetry. apply sublist_single; lia.
  }
  pose proof (H4 i ltac:(lia)) as Hbound.
  rewrite Hstep.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hstep :
    num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    subst num.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    replace (sublist i (i + 1) l) with (Znth i l 0 :: nil).
    - simpl. lia.
    - symmetry. apply sublist_single; lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact Hstep.
    + dump_pre_spatial.
      intros k_2 Hk_2.
      destruct (Z_lt_ge_dec k_2 i) as [Hlt | Hge].
      * apply H7. lia.
      * assert (k_2 = i) by lia.
        subst k_2.
        rewrite <- Hstep.
        lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros k Hk.
      apply H6. lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_2 : p003_below_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hstep :
    num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    subst num.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    replace (sublist i (i + 1) l) with (Znth i l 0 :: nil).
    - simpl. lia.
    - symmetry. apply sublist_single; lia.
  }
  Right.
  Exists i.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite <- Hstep. lia.
Qed.
