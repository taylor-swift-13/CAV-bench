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
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260717_14130316510_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.verify_20260717_14130316510_p077_iscuber Require Import p077_iscuber_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p077_iscuber.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof.
  intros x_pre Hge _ _.
  symmetry.
  apply Z.abs_eq.
  lia.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  intros x_pre Hlt _ _.
  rewrite Z.abs_neq.
  lia.
  lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_1_split_goal_1 : iscuber_entail_wit_1_split_goal_1.
Proof.
  intros a_pre Hlo Hhi.
  destruct (Z_le_gt_dec 0 a_pre) as [Hnonneg | Hneg].
  - rewrite Z.abs_eq.
    lia.
    lia.
  - rewrite Z.abs_neq.
    lia.
    lia.
Qed.

Lemma proof_of_iscuber_entail_wit_1_split_goal_2 : iscuber_entail_wit_1_split_goal_2.
Proof.
  intros a_pre _ _.
  destruct (Z_le_gt_dec 0 a_pre) as [Hnonneg | Hneg].
  - rewrite Z.abs_eq.
    lia.
    lia.
  - rewrite Z.abs_neq.
    lia.
    lia.
Qed.

Lemma proof_of_iscuber_entail_wit_1 : iscuber_entail_wit_1.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_3_split_goal_1 : iscuber_entail_wit_3_split_goal_1.
Proof.
  intros a_pre i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  split.
  - intro Hz.
    assert (i = 0) by nia.
    subst i.
    rewrite PreH2 in PreH1.
    nia.
  - replace (((((i + 1) - 1) * ((i + 1) - 1)) * ((i + 1) - 1))) with (((i * i) * i)) by nia.
    rewrite PreH2 in PreH1.
    exact PreH1.
Qed.

Lemma proof_of_iscuber_entail_wit_3_split_goal_2 : iscuber_entail_wit_3_split_goal_2.
Proof.
  intros a_pre i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  assert ((((i * i) * i) < 2146689000)).
  {
    rewrite PreH4 in PreH3.
    rewrite PreH2 in PreH1.
    nia.
  }
  nia.
Qed.

Lemma proof_of_iscuber_entail_wit_3 : iscuber_entail_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  intros x Hx.
  destruct Hx as [Hx0 Hxi].
  assert (x < i \/ x = i) by lia.
  destruct H as [Hlt | Heq].
  - apply PreH11.
    lia.
  - subst x.
    rewrite PreH2 in PreH1.
    exact PreH1.
Qed.

Lemma proof_of_iscuber_return_wit_1_split_goal_1 : iscuber_return_wit_1_split_goal_1.
Proof.
  intros a_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  unfold problem_77_spec_z.
  split.
  - intro H.
    exfalso.
    apply H.
    reflexivity.
  - intros [x Hx] Hfalse.
    assert (Hcube_abs : Zabs a_pre = ((Zabs x * Zabs x) * Zabs x)).
    { rewrite Hx. repeat rewrite Z.abs_mul. reflexivity. }
    assert (Hcube_lt : ((Zabs x * Zabs x) * Zabs x) < ((i * i) * i)).
    { rewrite <- Hcube_abs. exact PreH5. }
    assert (Hlt : Zabs x < i).
    {
      assert (0 <= Zabs x) by apply Z.abs_nonneg.
      destruct (Z_lt_ge_dec (Zabs x) i) as [Hlt | Hge]; auto.
      assert (Hi : i <= Zabs x) by lia.
      assert (Hi2 : i * i <= Zabs x * Zabs x).
      {
        apply Z.mul_le_mono_nonneg.
        all: lia.
      }
      assert (Hcube_ge : (i * i) * i <= (Zabs x * Zabs x) * Zabs x).
      {
        apply Z.mul_le_mono_nonneg.
        - lia.
        - exact Hi2.
        - nia.
        - nia.
      }
      lia.
    }
    specialize (PreH6 (Zabs x)).
    assert (0 <= Zabs x /\ Zabs x < i) by lia.
    specialize (PreH6 H).
    rewrite Hcube_abs in PreH6.
    apply PreH6.
    reflexivity.
Qed.

Lemma proof_of_iscuber_return_wit_1 : iscuber_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  exact (proof_of_iscuber_return_wit_1_split_goal_1 a_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_iscuber_return_wit_2_split_goal_1 : iscuber_return_wit_2_split_goal_1.
Proof.
  intros a_pre i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  unfold problem_77_spec_z.
  split.
  - intros _.
    destruct (Z_lt_ge_dec a_pre 0) as [Ha_neg | Ha_nonneg].
    + exists (- i).
      rewrite Z.abs_neq in PreH2 by lia.
      nia.
    + exists i.
      rewrite Z.abs_eq in PreH2 by lia.
      nia.
  - intros _.
    lia.
Qed.

Lemma proof_of_iscuber_return_wit_2 : iscuber_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  exact (proof_of_iscuber_return_wit_2_split_goal_1 a_pre i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11).
Qed.
