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
From SimpleC.EE.CAV.verify_20260720_01525514791_p124_valid_date Require Import p124_valid_date_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p124_valid_date.
Local Open Scope sac.

Lemma proof_of_p124_valid_date_safety_wit_18 : p124_valid_date_safety_wit_18.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength date (len + 1) (l ++ 0 :: nil)).
  Intros.
  assert (Hl : Zlength l = len).
  { rewrite Zlength_app in H4.
    rewrite Zlength_cons in H4.
    rewrite Zlength_nil in H4.
    simpl in H4.
    lia.
  }
  repeat rewrite app_Znth1 by (rewrite Hl; lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 0).
    assert (Hrange : 0 <= 0 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  assert (Hd1 : 48 <= Znth 1 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 1).
    assert (Hrange : 0 <= 1 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_19 : p124_valid_date_safety_wit_19.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength date (len + 1) (l ++ 0 :: nil)).
  Intros.
  assert (Hl : Zlength l = len).
  { rewrite Zlength_app in H4.
    rewrite Zlength_cons in H4.
    rewrite Zlength_nil in H4.
    simpl in H4.
    lia.
  }
  repeat rewrite app_Znth1 by (rewrite Hl; lia).
  assert (Hd1 : 48 <= Znth 1 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 1).
    assert (Hrange : 0 <= 1 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_20 : p124_valid_date_safety_wit_20.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength date (len + 1) (l ++ 0 :: nil)).
  Intros.
  assert (Hl : Zlength l = len).
  { rewrite Zlength_app in H4.
    rewrite Zlength_cons in H4.
    rewrite Zlength_nil in H4.
    simpl in H4.
    lia.
  }
  repeat rewrite app_Znth1 by (rewrite Hl; lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 0).
    assert (Hrange : 0 <= 0 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_21 : p124_valid_date_safety_wit_21.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength date (len + 1) (l ++ 0 :: nil)).
  Intros.
  assert (Hl : Zlength l = len).
  { rewrite Zlength_app in H4.
    rewrite Zlength_cons in H4.
    rewrite Zlength_nil in H4.
    simpl in H4.
    lia.
  }
  repeat rewrite app_Znth1 by (rewrite Hl; lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 0).
    assert (Hrange : 0 <= 0 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_27 : p124_valid_date_safety_wit_27.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength date (len + 1) (l ++ 0 :: nil)).
  Intros.
  assert (Hl : Zlength l = len).
  { rewrite Zlength_app in H4.
    rewrite Zlength_cons in H4.
    rewrite Zlength_nil in H4.
    simpl in H4.
    lia.
  }
  repeat rewrite app_Znth1 by (rewrite Hl; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 3).
    assert (Hrange : 0 <= 3 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 4).
    assert (Hrange : 0 <= 4 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_28 : p124_valid_date_safety_wit_28.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength date (len + 1) (l ++ 0 :: nil)).
  Intros.
  assert (Hl : Zlength l = len).
  { rewrite Zlength_app in H4.
    rewrite Zlength_cons in H4.
    rewrite Zlength_nil in H4.
    simpl in H4.
    lia.
  }
  repeat rewrite app_Znth1 by (rewrite Hl; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 4).
    assert (Hrange : 0 <= 4 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_29 : p124_valid_date_safety_wit_29.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength date (len + 1) (l ++ 0 :: nil)).
  Intros.
  assert (Hl : Zlength l = len).
  { rewrite Zlength_app in H4.
    rewrite Zlength_cons in H4.
    rewrite Zlength_nil in H4.
    simpl in H4.
    lia.
  }
  repeat rewrite app_Znth1 by (rewrite Hl; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 3).
    assert (Hrange : 0 <= 3 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_30 : p124_valid_date_safety_wit_30.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength date (len + 1) (l ++ 0 :: nil)).
  Intros.
  assert (Hl : Zlength l = len).
  { rewrite Zlength_app in H4.
    rewrite Zlength_cons in H4.
    rewrite Zlength_nil in H4.
    simpl in H4.
    lia.
  }
  repeat rewrite app_Znth1 by (rewrite Hl; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57).
  { unfold p124_valid_date.date_prefix_valid in H3.
    specialize (H3 3).
    assert (Hrange : 0 <= 3 < i) by lia.
    specialize (H3 Hrange).
    unfold p124_valid_date.date_char_valid in H3.
    cbn in H3.
    exact H3.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_1 : p124_valid_date_entail_wit_1.
Proof.
  pre_process_default.
  split_pure_spatial.
  - subst retval.
    rewrite <- H0.
    cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold p124_valid_date.date_prefix_valid.
      intros k [Hk1 Hk2].
      exfalso.
      lia.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_1 : p124_valid_date_entail_wit_2_1.
Proof.
  pre_process_default.
  subst i.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold p124_valid_date.date_prefix_valid.
      intros k Hk.
      destruct (Z_lt_ge_dec k 5) as [Hlt | Hge].
      * apply H6; lia.
      * assert (k = 5) by lia.
        subst k.
        unfold p124_valid_date.date_char_valid.
        cbn.
        destruct (Z_lt_ge_dec 5 (Zlength l)) as [Hl | Hl].
        -- rewrite app_Znth1 in H by lia.
           exact H.
        -- rewrite app_Znth2 in H by lia.
           destruct (Z.eq_dec (5 - Zlength l) 0) as [Heq | Hneq].
           ++ rewrite Heq in H.
              rewrite Znth0_cons in H.
              lia.
           ++ assert (5 - Zlength l > 0) by lia.
              rewrite Znth_cons in H by lia.
              unfold Znth in H.
              destruct (Z.to_nat (5 - Zlength l - 1)) eqn:Hn.
              ** simpl in H.
                 lia.
              ** simpl in H.
                 lia.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_2 : p124_valid_date_entail_wit_2_2.
Proof.
  pre_process_default.
  subst i.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold p124_valid_date.date_prefix_valid.
      intros k Hk.
      destruct (Z_lt_ge_dec k 2) as [Hlt | Hge].
      * match goal with
        | Hpref : p124_valid_date.date_prefix_valid 2 l |- _ =>
            apply Hpref; lia
        end.
      * assert (k = 2) by lia.
        subst k.
        unfold p124_valid_date.date_char_valid.
        cbn.
        destruct (Z_lt_ge_dec 2 (Zlength l)) as [Hl | Hl].
        -- rewrite app_Znth1 in H by lia.
           exact H.
        -- rewrite app_Znth2 in H by lia.
           destruct (Z.eq_dec (2 - Zlength l) 0) as [Heq | Hneq].
           ++ rewrite Heq in H.
              rewrite Znth0_cons in H.
              lia.
           ++ assert (2 - Zlength l > 0) by lia.
              rewrite Znth_cons in H by lia.
              unfold Znth in H.
              destruct (Z.to_nat (2 - Zlength l - 1)) eqn:Hn.
              ** simpl in H.
                 lia.
              ** simpl in H.
                 lia.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_3 : p124_valid_date_entail_wit_2_3.
Proof.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      assert (Hd : 48 <= Znth i l 0 <= 57).
      { destruct (Z_lt_ge_dec i (Zlength l)) as [Hl | Hl].
        - split.
          + repeat rewrite app_Znth1 in H0 by lia.
            lia.
          + repeat rewrite app_Znth1 in H by lia.
            lia.
        - rewrite app_Znth2 in H by lia.
          rewrite app_Znth2 in H0 by lia.
          destruct (Z.to_nat (i - Zlength l)) eqn:Hn.
          + cbn [nth] in H, H0.
            lia.
          + cbn [nth] in H, H0.
            lia.
      }
      unfold p124_valid_date.date_prefix_valid.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply H7; lia.
      * assert (k = i) by lia.
        subst k.
        unfold p124_valid_date.date_char_valid.
        cbn.
        exact Hd.
Qed.

Lemma proof_of_p124_valid_date_return_wit_1 : p124_valid_date_return_wit_1.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_2 : p124_valid_date_return_wit_2.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_3 : p124_valid_date_return_wit_3.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_4 : p124_valid_date_return_wit_4.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_5 : p124_valid_date_return_wit_5.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_6 : p124_valid_date_return_wit_6.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_7 : p124_valid_date_return_wit_7.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_8 : p124_valid_date_return_wit_8.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_9 : p124_valid_date_return_wit_9.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_10 : p124_valid_date_return_wit_10.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_11 : p124_valid_date_return_wit_11.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_12 : p124_valid_date_return_wit_12.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_13 : p124_valid_date_return_wit_13.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_14 : p124_valid_date_return_wit_14.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_15 : p124_valid_date_return_wit_15.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_16 : p124_valid_date_return_wit_16.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_17 : p124_valid_date_return_wit_17.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_18 : p124_valid_date_return_wit_18.
Proof.
  pre_process_default.
  lia.
Qed.
