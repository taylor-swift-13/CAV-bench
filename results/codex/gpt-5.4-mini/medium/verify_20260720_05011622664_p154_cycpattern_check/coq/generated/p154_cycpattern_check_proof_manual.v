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
From SimpleC.EE.CAV.verify_20260720_05011622664_p154_cycpattern_check Require Import p154_cycpattern_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p154_cycpattern_check.
Local Open Scope sac.

Lemma proof_of_rotation_match_at_entail_wit_1 : rotation_match_at_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold rotation_match_progress, rotation_prefix.
  split.
  - intros _ k Hk. exfalso. lia.
  - intros Hcontra. lia.
Qed.

Lemma proof_of_rotation_match_at_safety_wit_3 : rotation_match_at_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  replace (2147483647 ÷ 2) with 1073741823 in H4 by reflexivity.
  lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_3_1 : rotation_match_at_entail_wit_3_1.
Proof.
  pre_process.
  do 2 prop_apply CharArray.full_Zlength; Intros.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold rotation_match_progress, rotation_mismatch, rotation_prefix.
      split.
      * intros Heq. discriminate Heq.
      * intros _. exists j.
        split; [lia|].
        assert (Ha_len : Zlength a_l = n_pre) by
          (rewrite Zlength_app_cons in H33; lia).
        assert (Hb_len : Zlength b_l = m_pre) by
          (rewrite Zlength_app_cons in H32; lia).
        assert (Znth (pos_pre + j) (a_l ++ 0 :: nil) 0 = Znth (pos_pre + j) a_l 0) as Ha by
          (rewrite app_Znth1 by (rewrite Ha_len; lia); reflexivity).
        assert (Znth (shift_pre + j - m_pre) (b_l ++ 0 :: nil) 0 =
                Znth (shift_pre + j - m_pre) b_l 0) as Hb by
          (rewrite app_Znth1 by (rewrite Hb_len; lia); reflexivity).
        rewrite Ha in H.
        rewrite Hb in H.
        assert (Hrot0 : (shift_pre + j <? m_pre)%Z = false) by (apply Z.ltb_ge; lia).
        assert (Hrot : rot_index shift_pre j (Zlength b_l) = shift_pre + j - m_pre) by
          (unfold rot_index; rewrite Hb_len; rewrite Hrot0; reflexivity).
        rewrite Hrot.
        exact H.
Qed.
