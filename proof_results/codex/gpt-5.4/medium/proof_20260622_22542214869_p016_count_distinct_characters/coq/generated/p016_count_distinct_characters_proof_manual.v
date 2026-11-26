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
From SimpleC.EE.CAV.proof_20260622_22542214869_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p016_count_distinct_characters.
Local Open Scope sac.

Lemma proof_of_p016_count_distinct_characters_entail_wit_1 : p016_count_distinct_characters_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try solve [dump_pre_spatial; try lia; try assumption].
    dump_pre_spatial.
    unfold count_distinct_lower_upto, distinct_lower_prefix, collect_lower, sublist.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_1 : p016_count_distinct_characters_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try solve [dump_pre_spatial; try lia; try assumption].
    + dump_pre_spatial.
      rewrite app_Znth1 by lia.
      unfold lower.
      assert (Hupper : Znth i l 0 <= 90).
      { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
      assert (Hlower : 65 <= Znth i l 0).
      { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
      assert (His : is_upper_zb (Znth i l 0) = true).
      {
        unfold is_upper_zb.
        apply andb_true_intro.
        split; apply Z.leb_le; lia.
      }
      rewrite His.
      reflexivity.
    + dump_pre_spatial.
      unfold lower_seen_state, lower.
      repeat split.
      * lia.
      * rewrite app_Znth1 by lia.
        assert (Hupper : Znth i l 0 <= 90).
        { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
        assert (Hlower : 65 <= Znth i l 0).
        { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
        assert (His : is_upper_zb (Znth i l 0) = true).
        {
          unfold is_upper_zb.
          apply andb_true_intro.
          split; apply Z.leb_le; lia.
        }
        rewrite His.
        reflexivity.
      * intros Hseen1. lia.
      * intros k Hk. lia.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_2 : p016_count_distinct_characters_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try solve [dump_pre_spatial; try lia; try assumption].
    + dump_pre_spatial.
      rewrite app_Znth1 by lia.
      unfold lower.
      assert (Hlt : Znth i l 0 < 65).
      { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
      assert (His : is_upper_zb (Znth i l 0) = false).
      {
        unfold is_upper_zb.
        assert (Hltb : (65 <=? Znth i l 0) = false) by (apply Z.leb_gt; lia).
        rewrite Hltb.
        reflexivity.
      }
      rewrite His.
      reflexivity.
    + dump_pre_spatial.
      unfold lower_seen_state, lower.
      repeat split.
      * lia.
      * rewrite app_Znth1 by lia.
        assert (Hlt : Znth i l 0 < 65).
        { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
        assert (His : is_upper_zb (Znth i l 0) = false).
        {
          unfold is_upper_zb.
          assert (Hltb : (65 <=? Znth i l 0) = false) by (apply Z.leb_gt; lia).
          rewrite Hltb.
          reflexivity.
        }
        rewrite His.
        reflexivity.
      * intros Hseen1. lia.
      * intros k Hk. lia.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_3 : p016_count_distinct_characters_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try solve [dump_pre_spatial; try lia; try assumption].
    + dump_pre_spatial.
      rewrite app_Znth1 by lia.
      unfold lower.
      assert (Hupper : Znth i l 0 > 90).
      { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
      assert (Hlower : 65 <= Znth i l 0).
      { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
      assert (His : is_upper_zb (Znth i l 0) = false).
      {
        unfold is_upper_zb.
        assert (Hgtb : (Znth i l 0 <=? 90) = false) by (apply Z.leb_gt; lia).
        rewrite Hgtb.
        destruct (65 <=? Znth i l 0); reflexivity.
      }
      rewrite His.
      reflexivity.
    + dump_pre_spatial.
      unfold lower_seen_state, lower.
      repeat split.
      * lia.
      * rewrite app_Znth1 by lia.
        assert (Hupper : Znth i l 0 > 90).
        { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
        assert (Hlower : 65 <= Znth i l 0).
        { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by lia. lia. }
        assert (His : is_upper_zb (Znth i l 0) = false).
        {
          unfold is_upper_zb.
          assert (Hgtb : (Znth i l 0 <=? 90) = false) by (apply Z.leb_gt; lia).
          rewrite Hgtb.
          destruct (65 <=? Znth i l 0); reflexivity.
        }
        rewrite His.
        reflexivity.
      * intros Hseen1. lia.
      * intros k Hk. lia.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_1 : p016_count_distinct_characters_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try solve [dump_pre_spatial; try lia; try assumption].
    + dump_pre_spatial.
      match goal with
      | Hls : lower_seen_state _ _ _ _ _ |- _ =>
          unfold lower_seen_state in Hls;
          destruct Hls as [[Hseen0 | Hseen1] [Hc [Hseen_yes Hseen_no]]]
      end.
      repeat split.
      * lia.
      * exact Hc.
      * intros _. exists j. split; [lia |].
        rewrite app_Znth1 in H by lia.
        unfold lower.
        assert (Hupper : Znth j l 0 <= 90).
        { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) j) by lia. lia. }
        assert (Hlower : 65 <= Znth j l 0).
        { rewrite <- (@app_Znth1 Z 0 l (0 :: nil) j) by lia. lia. }
        assert (His : is_upper_zb (Znth j l 0) = true).
        {
          unfold is_upper_zb.
          apply andb_true_intro.
          split; apply Z.leb_le; lia.
        }
        rewrite His.
        exact H.
      * intros Hseen'. discriminate.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_2 : p016_count_distinct_characters_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold lower_seen_state in *.
      destruct H11 as [[Hseen0 | Hseen1] [Hc [Hseen_yes Hseen_no]]].
      repeat split.
      * lia.
      * exact Hc.
      * intros _. exists j. split; [lia |].
        unfold lower, is_upper_zb.
        rewrite Z.leb_gt by lia.
        exact H.
      * intros Hseen'. discriminate.
    + dump_pre_spatial. intros; eauto.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_3 : p016_count_distinct_characters_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold lower_seen_state in *.
      destruct H12 as [[Hseen0 | Hseen1] [Hc [Hseen_yes Hseen_no]]].
      repeat split.
      * lia.
      * exact Hc.
      * intros _. exists j. split; [lia |].
        unfold lower, is_upper_zb.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_gt by lia.
        exact H.
      * intros Hseen'. discriminate.
    + dump_pre_spatial. intros; eauto.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_4 : p016_count_distinct_characters_entail_wit_3_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. intros; eauto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold lower_seen_state in *.
      destruct H12 as [[Hseen0 | Hseen1] [Hc [Hseen_yes Hseen_no]]].
      repeat split.
      * destruct Hseen0; lia.
      * exact Hc.
      * intros Hseen'. apply Hseen_yes in Hseen'.
        exact Hseen'.
      * intros Hseen'.
        apply Hseen_no in Hseen'.
        intros k Hk.
        destruct (Z.eq_dec k j) as [-> | Hneq].
        -- unfold lower, is_upper_zb.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_gt by lia.
           exact H.
        -- apply Hseen'. lia.
    + dump_pre_spatial. intros; eauto.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_5 : p016_count_distinct_characters_entail_wit_3_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold lower_seen_state in *.
      destruct H11 as [[Hseen0 | Hseen1] [Hc [Hseen_yes Hseen_no]]].
      repeat split.
      * destruct Hseen0; lia.
      * exact Hc.
      * intros Hseen'. apply Hseen_yes in Hseen'.
        exact Hseen'.
      * intros Hseen'.
        apply Hseen_no in Hseen'.
        intros k Hk.
        destruct (Z.eq_dec k j) as [-> | Hneq].
        -- unfold lower, is_upper_zb.
           rewrite Z.leb_gt by lia.
           exact H.
        -- apply Hseen'. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_6 : p016_count_distinct_characters_entail_wit_3_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold lower_seen_state in *.
      destruct H12 as [[Hseen0 | Hseen1] [Hc [Hseen_yes Hseen_no]]].
      repeat split.
      * destruct Hseen0; lia.
      * exact Hc.
      * intros Hseen'. apply Hseen_yes in Hseen'.
        exact Hseen'.
      * intros Hseen'.
        apply Hseen_no in Hseen'.
        intros k Hk.
        destruct (Z.eq_dec k j) as [-> | Hneq].
        -- unfold lower, is_upper_zb.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           exact H.
        -- apply Hseen'. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_1 : p016_count_distinct_characters_entail_wit_4_1.
Proof. Admitted. 

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_2 : p016_count_distinct_characters_entail_wit_4_2.
Proof. Admitted. 

Lemma proof_of_p016_count_distinct_characters_return_wit_1 : p016_count_distinct_characters_return_wit_1.
Proof. Admitted. 
