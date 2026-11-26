Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260720_203444v_p077_iscuber Require Import p077_iscuber_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p077_iscuber_entail_wit_2 : p077_iscuber_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + apply (PreH8 k). lia.
    + assert (k = i) by lia.
      subst k.
      intros Heq.
      apply PreH2.
      symmetry.
      exact Heq.
Qed.

Lemma proof_of_p077_iscuber_entail_wit_4 : p077_iscuber_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + apply (PreH8 k). lia.
    + assert (k = i) by lia.
      subst k.
      intros Heq.
      apply PreH2.
      symmetry.
      exact Heq.
Qed.

Lemma proof_of_p077_iscuber_return_wit_1 : p077_iscuber_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intro Hex.
      destruct Hex as [kw Hcube].
      assert (0 <= kw) by nia.
      assert (kw < 1291) by nia.
      assert (kw < i) by lia.
      pose proof (PreH6 kw ltac:(lia)) as Hneq.
      exfalso.
      apply Hneq.
      exact Hcube.
Qed.

Lemma proof_of_p077_iscuber_return_wit_2 : p077_iscuber_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intro Hex.
      destruct Hex as [kw Hcube].
      assert (kw < 0) by nia.
      pose (j := - kw).
      assert (0 <= j) by (unfold j; nia).
      assert (a_pre = - ((j * j) * j)) as Hneg by (unfold j; nia).
      assert (j < 1291).
      { rewrite Hneg in Hcube. nia. }
      assert (j < i) by lia.
      pose proof (PreH6 j ltac:(lia)) as Hneq.
      exfalso.
      apply Hneq.
      exact Hneg.
Qed.

Lemma proof_of_p077_iscuber_return_wit_3 : p077_iscuber_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intro Hex.
      destruct Hex as [kw Hcube].
      assert (kw < 0) by nia.
      pose (j := - kw).
      assert (0 <= j) by (unfold j; nia).
      assert (a_pre = - ((j * j) * j)) as Hneg by (unfold j; nia).
      assert (((j * j) * j) < ((i * i) * i)) as Hcube_lt.
      { rewrite Hneg in PreH1. nia. }
      assert (j < i).
      {
        destruct (Z_le_gt_dec i j) as [Hij | Hij].
        - assert (i * i <= j * j) by nia.
          assert ((i * i) * i <= (j * j) * i) by nia.
          assert ((j * j) * i <= (j * j) * j) by nia.
          lia.
        - lia.
      }
      pose proof (PreH8 j ltac:(lia)) as Hneq.
      exfalso.
      apply Hneq.
      exact Hneg.
Qed.

Lemma proof_of_p077_iscuber_return_wit_4 : p077_iscuber_return_wit_4.
Proof.
  pre_process.
  Exists (- i).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. nia.
Qed.

Lemma proof_of_p077_iscuber_return_wit_5 : p077_iscuber_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intro Hex.
      destruct Hex as [kw Hcube].
      assert (0 <= kw) by nia.
      destruct (Z_lt_ge_dec kw i) as [Hlt | Hge].
      * pose proof (PreH8 kw ltac:(lia)) as Hneq.
        exfalso.
        apply Hneq.
        exact Hcube.
      * assert (i * i <= kw * kw) by nia.
        assert ((i * i) * i <= (kw * kw) * i) by nia.
        assert ((kw * kw) * i <= (kw * kw) * kw) by nia.
        lia.
Qed.

Lemma proof_of_p077_iscuber_return_wit_6 : p077_iscuber_return_wit_6.
Proof.
  pre_process.
  Exists i.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. nia.
Qed.
