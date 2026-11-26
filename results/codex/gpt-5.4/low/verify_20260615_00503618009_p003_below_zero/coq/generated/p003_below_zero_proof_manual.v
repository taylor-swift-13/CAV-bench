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
From SimpleC.EE.CAV.verify_20260615_00503618009_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hprefix_bound :
    INT_MIN <= sum (sublist 0 (i + 1) l) <= INT_MAX).
  {
    apply H4.
    lia.
  }
  assert (Hsum_step : num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    rewrite H2.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    lia.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum_step : num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    rewrite H3.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H3.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Heq].
      * apply H4. lia.
      * assert (k = i) by lia.
        subst k.
        rewrite <- Hsum_step.
        lia.
    + dump_pre_spatial. exact H5.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      apply H3.
      lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_2 : p003_below_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum_step : num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    rewrite H3.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    lia.
  }
  Right.
  Exists i.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. discriminate.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite <- Hsum_step. lia.
Qed.
