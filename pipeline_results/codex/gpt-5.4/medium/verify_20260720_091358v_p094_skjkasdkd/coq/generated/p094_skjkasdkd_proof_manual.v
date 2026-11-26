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
From SimpleC.EE.CAV.verify_20260720_091358v_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p094_skjkasdkd.
Local Open Scope sac.

Lemma proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  pre_process_default.
  split_pures.
  - assert (Hjpos : 0 < j) by lia.
    pose proof (Z.quot_rem x j ltac:(lia)) as Hdiv.
    pose proof (Z.rem_bound_pos_pos x j ltac:(lia) ltac:(lia)) as Hrem.
    rewrite Z.mul_comm in Hdiv.
    change (Z.rem x j <> 0) in H.
    destruct Hrem as [Hremnonneg Hremlt].
    assert (Hrempos : 0 < Z.rem x j).
    {
      destruct (Z_lt_ge_dec 0 (Z.rem x j)) as [Hrempos | Hremnpos]; auto.
      assert (Heq : Z.rem x j = 0) by lia.
      apply H in Heq.
      contradiction.
    }
    assert (Hsq_lt : j * j < x).
    {
      assert (Hmul_le : j * j <= (x ÷ j) * j).
      {
        apply Z.mul_le_mono_nonneg_r; lia.
      }
      lia.
    }
    assert (Hsq_ge : j + 1 <= j * j).
    {
      assert (Hprod_nonneg : 0 <= (j - 2) * (j + 1)).
      {
        apply Z.mul_nonneg_nonneg; lia.
      }
      assert (Hid : j * j - (j + 1) = (j - 2) * (j + 1) + 1) by ring.
      lia.
    }
    assert (Hjx : j + 1 <= x) by lia.
    dump_pre_spatial.
    match goal with
    | Hxbound : x <= Int.max_signed |- _ =>
        eapply Z.le_trans; [exact Hjx | exact Hxbound]
    | Hxbound : x <= INT_MAX |- _ =>
        eapply Z.le_trans; [exact Hjx | exact Hxbound]
    | Hxbound : x <= 2147483647 |- _ =>
        eapply Z.le_trans; [exact Hjx | exact Hxbound]
    end.
  - lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Proof.
  pre_process_default.
  split_pures.
  - assert (Hjpos : 0 < j) by lia.
    pose proof (Z.quot_rem x j ltac:(lia)) as Hdiv.
    rewrite Z.mul_comm in Hdiv.
    assert (Hsq_le : j * j <= x).
    {
      assert (Hmul_le : j * j <= (x ÷ j) * j).
      {
        apply Z.mul_le_mono_nonneg_r; lia.
      }
      lia.
    }
    assert (Hsq_ge : j + 1 <= j * j).
    {
      assert (Hprod_nonneg : 0 <= (j - 2) * (j + 1)).
      {
        apply Z.mul_nonneg_nonneg; lia.
      }
      assert (Hid : j * j - (j + 1) = (j - 2) * (j + 1) + 1) by ring.
      lia.
    }
    assert (Hjx : j + 1 <= x) by lia.
    dump_pre_spatial.
    match goal with
    | Hxbound : x <= Int.max_signed |- _ =>
        eapply Z.le_trans; [exact Hjx | exact Hxbound]
    | Hxbound : x <= INT_MAX |- _ =>
        eapply Z.le_trans; [exact Hjx | exact Hxbound]
    | Hxbound : x <= 2147483647 |- _ =>
        eapply Z.le_trans; [exact Hjx | exact Hxbound]
    end.
  - lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Proof.
  pre_process_default.
  entailer!.
  left.
  split.
  - reflexivity.
  - intros q HIn.
    rewrite Zsublist_nil in HIn by lia.
    inversion HIn.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Proof.
  pre_process_default.
  entailer!.
  - assert (0 < (Znth i l 0) ÷ 2) by (apply Z.quot_str_pos; lia).
    lia.
  - intros _. intros d [? ?]. lia.
  - intros Hc. contradiction.
Qed.
