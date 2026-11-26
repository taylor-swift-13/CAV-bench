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
From SimpleC.EE.CAV.verify_20260611_15052211889_p003_below_zero Require Import p003_below_zero_goal.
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
  assert (Hbounds : (INT_MIN <= sum (sublist 0 (i + 1) l)) /\ (sum (sublist 0 (i + 1) l) <= INT_MAX)).
  { apply H2. lia. }
  destruct Hbounds as [Hmin Hmax].
  split_pures.
  - dump_pre_spatial.
    rewrite H3.
    rewrite (sublist_split 0 (i + 1) i l) in Hmax by lia.
    rewrite sum_app in Hmax.
    rewrite (sublist_single 0 i l) in Hmax by (rewrite Hlen; lia).
    simpl in Hmax.
    lia.
  - dump_pre_spatial.
    rewrite H3.
    rewrite (sublist_split 0 (i + 1) i l) in Hmin by lia.
    rewrite sum_app in Hmin.
    rewrite (sublist_single 0 i l) in Hmin by (rewrite Hlen; lia).
    simpl in Hmin.
    lia.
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
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial.
      rewrite H3.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
      simpl.
      lia.
    + dump_pre_spatial. exact H4.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_3 : p003_below_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      intros k_2 Hk2.
      assert (k_2 < i \/ k_2 = i) by lia.
      destruct H5 as [Hlt | Heq].
      * apply H4. lia.
      * subst k_2. rewrite <- H3. lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  pre_process.
  left.
  simpl.
  split.
  - reflexivity.
  - split.
    + intros k Hk.
      assert (k < i) by lia.
      apply H4.
      lia.
    + exact H5.
Qed.
