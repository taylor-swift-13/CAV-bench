Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Arith.PeanoNat.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260712_1007282896_p130_tri Require Import p130_tri_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p130_tri.
Local Open Scope sac.

Lemma tri_even_formula : forall i, 2 <= i -> Z.even i = true -> tri i = 1 + Z.quot i 2.
Proof.
  intros i Hi Heven.
  unfold tri.
  assert (Hfuel : (Z.to_nat i >= 2)%nat) by lia.
  destruct (Z.to_nat i) as [|n] eqn:Htn.
  - exfalso. lia.
  - destruct n as [|n].
    + exfalso. lia.
    + simpl.
      rewrite (proj2 (Z.eqb_neq i 0)) by lia.
      rewrite (proj2 (Z.eqb_neq i 1)) by lia.
      rewrite Heven.
      reflexivity.
Qed.

Lemma proof_of_p130_tri_safety_wit_14 : p130_tri_safety_wit_14.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - dump_pre_spatial.
    match goal with
    | H : tri_seq_int_range _ |- _ =>
        red in H; destruct H as [H_tri H_range]
    end.
    assert (H_bound : 2 <= i <= n_pre) by lia.
    destruct (H_range i H_bound) as [H_lo H_hi].
    destruct H_lo as [H_lo1 H_lo2].
    assumption.
  - dump_pre_spatial.
    match goal with
    | H : tri_seq_int_range _ |- _ =>
        red in H; destruct H as [H_tri H_range]
    end.
    assert (H_bound : 2 <= i <= n_pre) by lia.
    destruct (H_range i H_bound) as [H_lo H_hi].
    destruct H_lo as [H_lo1 H_lo2].
    assumption.
Qed.

Lemma proof_of_p130_tri_safety_wit_18 : p130_tri_safety_wit_18.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - dump_pre_spatial.
    match goal with
    | H : forall k, (0 <= k /\ k < _) -> Znth k ?ll 0 = tri k |- _ =>
        assert (Hz1 : Znth (i-1) ll 0 = tri (i-1)) by (apply H; lia);
        assert (Hz2 : Znth (i-2) ll 0 = tri (i-2)) by (apply H; lia)
    end.
    rewrite Hz1, Hz2.
    match goal with
    | H : tri_seq_int_range _ |- _ =>
        red in H; destruct H as [H_tri H_range]
    end.
    assert (H_bound : 2 <= i <= n_pre) by lia.
    destruct (H_range i H_bound) as [H_lo H_hi].
    destruct H_hi as [H_hi1 H_hi2].
    assumption.
  - dump_pre_spatial.
    match goal with
    | H : forall k, (0 <= k /\ k < _) -> Znth k ?ll 0 = tri k |- _ =>
        assert (Hz1 : Znth (i-1) ll 0 = tri (i-1)) by (apply H; lia);
        assert (Hz2 : Znth (i-2) ll 0 = tri (i-2)) by (apply H; lia)
    end.
    rewrite Hz1, Hz2.
    match goal with
    | H : tri_seq_int_range _ |- _ =>
        red in H; destruct H as [H_tri H_range]
    end.
    assert (H_bound : 2 <= i <= n_pre) by lia.
    destruct (H_range i H_bound) as [H_lo H_hi].
    destruct H_hi as [H_hi1 H_hi2].
    assumption.
Qed.

Lemma proof_of_p130_tri_safety_wit_21 : p130_tri_safety_wit_21.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - dump_pre_spatial.
    match goal with
    | H : forall k, (0 <= k /\ k < _) -> Znth k ?ll 0 = tri k |- _ =>
        assert (Hz1 : Znth (i-1) ll 0 = tri (i-1)) by (apply H; lia);
        assert (Hz2 : Znth (i-2) ll 0 = tri (i-2)) by (apply H; lia)
    end.
    rewrite Hz1, Hz2.
    match goal with
    | H : tri_seq_int_range _ |- _ =>
        red in H; destruct H as [H_tri H_range]
    end.
    assert (H_bound : 2 <= i <= n_pre) by lia.
    destruct (H_range i H_bound) as [H_lo H_hi].
    destruct H_hi as [H_hi1 H_hi2].
    assert (Hquot : 0 <= Z.quot (i+1) 2).
    { apply Z.quot_pos; lia. }
    lia.
  - dump_pre_spatial.
    match goal with
    | H : forall k, (0 <= k /\ k < _) -> Znth k ?ll 0 = tri k |- _ =>
        assert (Hz1 : Znth (i-1) ll 0 = tri (i-1)) by (apply H; lia);
        assert (Hz2 : Znth (i-2) ll 0 = tri (i-2)) by (apply H; lia)
    end.
    rewrite Hz1, Hz2.
    match goal with
    | H : forall k_2, (0 <= k_2 /\ k_2 < _) -> 0 <= tri k_2 |- _ =>
        assert (Hpos1 : 0 <= tri (i-1)) by (apply H; lia);
        assert (Hpos2 : 0 <= tri (i-2)) by (apply H; lia)
    end.
    lia.
Qed.

Lemma proof_of_p130_tri_safety_wit_22 : p130_tri_safety_wit_22.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - dump_pre_spatial.
    match goal with
    | H : forall k, (0 <= k /\ k < _) -> Znth k ?ll 0 = tri k |- _ =>
        assert (Hz1 : Znth (i-1) ll 0 = tri (i-1)) by (apply H; lia);
        assert (Hz2 : Znth (i-2) ll 0 = tri (i-2)) by (apply H; lia)
    end.
    rewrite Hz1, Hz2.
    match goal with
    | H : tri_seq_int_range _ |- _ =>
        red in H; destruct H as [H_tri H_range]
    end.
    assert (H_bound : 2 <= i <= n_pre) by lia.
    destruct (H_range i H_bound) as [H_lo H_hi].
    destruct H_hi as [H_hi1 H_hi2].
    assert (Hquot : 0 <= Z.quot (i+1) 2).
    { apply Z.quot_pos; lia. }
    lia.
  - dump_pre_spatial.
    match goal with
    | H : forall k, (0 <= k /\ k < _) -> Znth k ?ll 0 = tri k |- _ =>
        assert (Hz1 : Znth (i-1) ll 0 = tri (i-1)) by (apply H; lia);
        assert (Hz2 : Znth (i-2) ll 0 = tri (i-2)) by (apply H; lia)
    end.
    rewrite Hz1, Hz2.
    match goal with
    | H : forall k_2, (0 <= k_2 /\ k_2 < _) -> 0 <= tri k_2 |- _ =>
        assert (Hpos1 : 0 <= tri (i-1)) by (apply H; lia);
        assert (Hpos2 : 0 <= tri (i-2)) by (apply H; lia)
    end.
    lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_1 : p130_tri_entail_wit_1.
Proof.
  pre_process.
  admit.
Admitted.

Lemma proof_of_p130_tri_entail_wit_2_1 : p130_tri_entail_wit_2_1.
Proof.
  pre_process.
  admit.
Admitted.

Lemma proof_of_p130_tri_entail_wit_2_2 : p130_tri_entail_wit_2_2.
Proof.
  pre_process.
  admit.
Admitted.

Lemma proof_of_p130_tri_return_wit_1 : p130_tri_return_wit_1.
Proof.
  pre_process.
  admit.
Admitted.

Lemma proof_of_p130_tri_return_wit_2 : p130_tri_return_wit_2.
Proof.
  pre_process.
  admit.
Admitted.