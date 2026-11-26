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
From SimpleC.EE.CAV.verify_20260622_11563224890_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Proof.
  unfold p003_below_zero_safety_wit_3.
  intros ops_sz ops l num i.
  Intros_p Hilt.
  Intros_p Hops_low.
  Intros_p Hops_high.
  Intros_p Hilow.
  Intros_p Hile.
  Intros_p Hnumeq.
  Intros_p Hpos.
  Intros_p Hrange.
  split_pures.
  - dump_pre_spatial.
    destruct (Hrange i) as [Hlo Hhi].
    { lia. }
    rewrite Hnumeq in Hlo, Hhi.
    rewrite (sublist_split 0 (i + 1) i l) in Hlo by lia.
    rewrite (sublist_single 0 i l) in Hlo by lia.
    simpl in Hlo.
    rewrite sum_app in Hlo.
    simpl in Hlo.
    rewrite (sublist_split 0 (i + 1) i l) in Hhi by lia.
    rewrite (sublist_single 0 i l) in Hhi by lia.
    simpl in Hhi.
    rewrite sum_app in Hhi.
    simpl in Hhi.
    lia.
  - dump_pre_spatial.
    destruct (Hrange i) as [Hlo Hhi].
    { lia. }
    rewrite Hnumeq in Hlo, Hhi.
    rewrite (sublist_split 0 (i + 1) i l) in Hlo by lia.
    rewrite (sublist_single 0 i l) in Hlo by lia.
    simpl in Hlo.
    rewrite sum_app in Hlo.
    simpl in Hlo.
    rewrite (sublist_split 0 (i + 1) i l) in Hhi by lia.
    rewrite (sublist_single 0 i l) in Hhi by lia.
    simpl in Hhi.
    rewrite sum_app in Hhi.
    simpl in Hhi.
    lia.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk. lia.
    + dump_pre_spatial. exact H1.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H5.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i l) by lia.
      simpl. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk' : 0 <= k < i \/ k = i) by lia.
      destruct Hk' as [Hklt | Hkeq].
      * apply H6. lia.
      * subst k.
        rewrite H5.
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite sum_app.
        rewrite (sublist_single 0 i l) by lia.
        simpl. lia.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - assert (Hi : i = operations_size_pre) by lia.
    subst i.
    left.
    split_pure_spatial.
    + cancel (IntArray.full operations_pre operations_size_pre l).
    + split_pures.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial.
        intros k Hk.
        apply H4.
        lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_2 : p003_below_zero_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - right.
    exists i.
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H5.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i l) by lia.
      simpl. lia.
Qed.

