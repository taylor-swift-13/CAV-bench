Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260716_010850v_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.verify_20260716_010850v_p077_iscuber Require Import p077_iscuber_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p077_iscuber_entail_wit_2_1 : p077_iscuber_entail_wit_2_1.
Proof.
  right.
  pre_process.
Qed.

Lemma proof_of_p077_iscuber_entail_wit_2_2 : p077_iscuber_entail_wit_2_2.
Proof.
  right.
  pre_process.
Qed.

Lemma proof_of_p077_iscuber_return_wit_1 : p077_iscuber_return_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  intro Hret.
  left.
  split; [lia|].
  intros j Hj.
  destruct (Z_lt_ge_dec j i_5) as [Hlt | Hge].
  - apply PreH7.
    lia.
  - assert (Hdiff:
        ((j * j) * j) - ((i_5 * i_5) * i_5) =
        (j - i_5) * (j * j + j * i_5 + i_5 * i_5)) by ring.
    assert (Hnonneg: 0 <= ((j * j) * j) - ((i_5 * i_5) * i_5)).
    { rewrite Hdiff.
      apply Z.mul_nonneg_nonneg; nia. }
    assert (Hmono: ((i_5 * i_5) * i_5) <= ((j * j) * j)) by lia.
    clear Hdiff Hnonneg.
    lia.
Qed.

Lemma proof_of_p077_iscuber_return_wit_2 : p077_iscuber_return_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  intro Hret.
  right.
  split; [lia|].
  intros j Hj.
  destruct (Z_lt_ge_dec j i_5) as [Hlt | Hge].
  - rewrite <- PreH5.
    apply PreH8.
    lia.
  - assert (Hdiff:
        ((j * j) * j) - ((i_5 * i_5) * i_5) =
        (j - i_5) * (j * j + j * i_5 + i_5 * i_5)) by ring.
    assert (Hnonneg: 0 <= ((j * j) * j) - ((i_5 * i_5) * i_5)).
    { rewrite Hdiff.
      apply Z.mul_nonneg_nonneg; nia. }
    assert (Hmono: ((i_5 * i_5) * i_5) <= ((j * j) * j)) by lia.
    clear Hdiff Hnonneg.
    rewrite PreH5 in PreH1.
    lia.
Qed.

Lemma proof_of_p077_iscuber_return_wit_3 : p077_iscuber_return_wit_3.
Proof.
  right.
  pre_process.
  entailer!.
  intro Hret.
  left.
  split; [lia|].
  exists i_5.
  lia.
Qed.

Lemma proof_of_p077_iscuber_return_wit_4 : p077_iscuber_return_wit_4.
Proof.
  right.
  pre_process.
  entailer!.
  intro Hret.
  right.
  split; [lia|].
  exists i_5.
  split; [lia|].
  rewrite <- PreH6.
  exact PreH1.
Qed.
