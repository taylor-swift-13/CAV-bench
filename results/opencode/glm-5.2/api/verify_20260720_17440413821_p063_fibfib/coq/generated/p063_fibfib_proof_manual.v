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
From SimpleC.EE.CAV.verify_20260720_17440413821_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hb := H3 i (conj H4 H)).
    destruct Hb as [Hab Habc].
    rewrite <- H6, <- H7, <- H8 in Habc.
    lia.
  - dump_pre_spatial.
    assert (Hb := H3 i (conj H4 H)).
    destruct Hb as [Hab Habc].
    rewrite <- H6, <- H7, <- H8 in Habc.
    lia.
Qed.

Lemma proof_of_p063_fibfib_safety_wit_13 : p063_fibfib_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hb := H3 i (conj H4 H)).
    destruct Hb as [Hab Habc].
    rewrite <- H6, <- H7 in Hab.
    lia.
  - dump_pre_spatial.
    assert (Hb := H3 i (conj H4 H)).
    destruct Hb as [Hab Habc].
    rewrite <- H6, <- H7 in Hab.
    lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. replace (i + 1 - 3) with (i - 2) by lia. exact H7.
    + dump_pre_spatial. replace (i + 1 - 2) with (i - 1) by lia. exact H8.
    + dump_pre_spatial.
      replace (i + 1 - 1) with i by lia.
      assert (Hfib : fibfib i = fibfib (i-1) + fibfib (i-2) + fibfib (i-3)).
      {
        unfold fibfib.
        remember (i-3) as m eqn:Hm.
        assert (Hmge : 0 <= m) by lia.
        assert (Hi' : i = Z.succ (Z.succ (Z.succ m))) by lia.
        assert (Hi1' : i-1 = Z.succ (Z.succ m)) by lia.
        assert (Hi2' : i-2 = Z.succ m) by lia.
        rewrite Hi1', Hi2', Hi'.
        rewrite !Z2Nat.inj_succ by lia.
        simpl.
        rewrite Nat2Z.inj_add.
        rewrite Nat2Z.inj_add.
        lia.
      }
      rewrite Hfib.
      rewrite <- H6, <- H7, <- H8.
      lia.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + exact H0.
    + assert (Hi : i = n_pre + 1) by lia.
      subst i.
      replace (n_pre + 1 - 1) with n_pre in H8 by lia.
      exact H8.
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + exact H2.
    + subst n_pre. unfold fibfib. simpl. reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + exact H1.
    + subst n_pre. unfold fibfib. simpl. reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + exact H0.
    + subst n_pre. unfold fibfib. simpl. reflexivity.
Qed.
