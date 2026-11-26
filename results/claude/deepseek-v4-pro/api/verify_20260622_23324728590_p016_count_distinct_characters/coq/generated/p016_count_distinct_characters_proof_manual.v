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
From SimpleC.EE.CAV.verify_20260622_23324728590_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal.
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
  pre_process. subst retval.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)). cancel.
  - split_pures.
    { dump_pre_spatial. exact H5. }
    { dump_pre_spatial. exact H3. }
    { dump_pre_spatial. exact H1. }
    { dump_pre_spatial. exact H2. }
    { dump_pre_spatial. lia. }
    { dump_pre_spatial. exact H1. }
    { dump_pre_spatial. lia. }
    { dump_pre_spatial. lia. }
    { dump_pre_spatial. unfold count_distinct_lower_upto, distinct_lower_prefix. unfold sublist. simpl. reflexivity. }
    { dump_pre_spatial. exact H6. }
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_1 : p016_count_distinct_characters_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H3.
    2: dump_pre_spatial; exact H4.
    3: dump_pre_spatial; exact H5.
    4: dump_pre_spatial; exact H6.
    5: dump_pre_spatial; exact H7.
    6: dump_pre_spatial; exact H1.
    7: dump_pre_spatial; exact H9.
    8: dump_pre_spatial; exact H10.
    9: dump_pre_spatial; exact H11.
    10: { dump_pre_spatial.
          unfold lower.
          assert (Hc: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc in H. rewrite is_upper_zb_true by lia. lia. }
    11: dump_pre_spatial; lia.
    12: dump_pre_spatial; exact H7.
    13: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc in H.
          split; [left; reflexivity | split; [unfold lower; rewrite is_upper_zb_true by lia; lia | split; [intros Hseen; inversion Hseen | intros Hseen k Hk; exfalso; lia]]]. }
    14: dump_pre_spatial; exact H12.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_2 : p016_count_distinct_characters_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H2.
    2: dump_pre_spatial; exact H3.
    3: dump_pre_spatial; exact H4.
    4: dump_pre_spatial; exact H5.
    5: dump_pre_spatial; exact H6.
    6: dump_pre_spatial; exact H0.
    7: dump_pre_spatial; exact H8.
    8: dump_pre_spatial; exact H9.
    9: dump_pre_spatial; exact H10.
    10: { dump_pre_spatial.
          assert (Hc: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc. unfold lower. rewrite is_upper_zb_false_lt by lia. reflexivity. }
    11: dump_pre_spatial; lia.
    12: dump_pre_spatial; exact H6.
    13: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc.
          split; [left; reflexivity | split; [unfold lower; rewrite is_upper_zb_false_lt by lia; reflexivity | split; [intros Hseen; inversion Hseen | intros Hseen k Hk; exfalso; lia]]]. }
    14: dump_pre_spatial; exact H11.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_3 : p016_count_distinct_characters_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H3.
    2: dump_pre_spatial; exact H4.
    3: dump_pre_spatial; exact H5.
    4: dump_pre_spatial; exact H6.
    5: dump_pre_spatial; exact H7.
    6: dump_pre_spatial; exact H1.
    7: dump_pre_spatial; exact H9.
    8: dump_pre_spatial; exact H10.
    9: dump_pre_spatial; exact H11.
    10: { dump_pre_spatial.
          assert (Hc: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc. unfold lower. rewrite is_upper_zb_false_gt by lia. reflexivity. }
    11: dump_pre_spatial; lia.
    12: dump_pre_spatial; exact H7.
    13: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc.
          split; [left; reflexivity | split; [unfold lower; rewrite is_upper_zb_false_gt by lia; reflexivity | split; [intros Hseen; inversion Hseen | intros Hseen k Hk; exfalso; lia]]]. }
    14: dump_pre_spatial; exact H12.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_1 : p016_count_distinct_characters_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H4.
    2: dump_pre_spatial; exact H5.
    3: dump_pre_spatial; exact H6.
    4: dump_pre_spatial; exact H7.
    5: dump_pre_spatial; exact H8.
    6: dump_pre_spatial; exact H9.
    7: dump_pre_spatial; exact H10.
    8: dump_pre_spatial; exact H11.
    9: dump_pre_spatial; exact H12.
    10: dump_pre_spatial; exact H13.
    11: dump_pre_spatial; lia.
    12: dump_pre_spatial; lia.
    13: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth j (l ++ 0 :: nil) 0 = Znth j l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc in H.
          unfold lower_seen_state in H16.
          destruct H16 as [[Hseen0 | Hseen1] [Hclower [Hseen1_imp Hseen0_imp]]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1'; exists j; split; [lia|unfold lower; rewrite is_upper_zb_true by lia; rewrite <- Hclower; lia] | intros Hseen0'; inversion Hseen0']]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1'; exists j; split; [lia|unfold lower; rewrite is_upper_zb_true by lia; rewrite <- Hclower; lia] | intros Hseen0'; inversion Hseen0']]]. }
    14: dump_pre_spatial; exact H17.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_2 : p016_count_distinct_characters_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H1.
    2: dump_pre_spatial; exact H2.
    3: dump_pre_spatial; exact H3.
    4: dump_pre_spatial; exact H4.
    5: dump_pre_spatial; exact H5.
    6: dump_pre_spatial; exact H6.
    7: dump_pre_spatial; exact H7.
    8: dump_pre_spatial; exact H8.
    9: dump_pre_spatial; exact H9.
    10: dump_pre_spatial; exact H10.
    11: dump_pre_spatial; exact H11.
    12: dump_pre_spatial; lia.
    13: dump_pre_spatial; lia.
    14: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth j (l ++ 0 :: nil) 0 = Znth j l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc in H.
          unfold lower_seen_state in H14.
          destruct H14 as [[Hseen0 | Hseen1] [Hclower [Hseen1_imp Hseen0_imp]]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1'; exists j; split; [lia|unfold lower; rewrite is_upper_zb_false_lt by lia; rewrite <- Hclower; lia] | intros Hseen0'; inversion Hseen0']]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1'; exists j; split; [lia|unfold lower; rewrite is_upper_zb_false_lt by lia; rewrite <- Hclower; lia] | intros Hseen0'; inversion Hseen0']]]. }
    15: dump_pre_spatial; exact H15.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_3 : p016_count_distinct_characters_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H1.
    2: dump_pre_spatial; exact H2.
    3: dump_pre_spatial; exact H3.
    4: dump_pre_spatial; exact H4.
    5: dump_pre_spatial; exact H5.
    6: dump_pre_spatial; exact H6.
    7: dump_pre_spatial; exact H7.
    8: dump_pre_spatial; exact H8.
    9: dump_pre_spatial; exact H9.
    10: dump_pre_spatial; exact H10.
    11: dump_pre_spatial; exact H11.
    12: dump_pre_spatial; lia.
    13: dump_pre_spatial; lia.
    14: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth j (l ++ 0 :: nil) 0 = Znth j l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc in H.
          unfold lower_seen_state in H14.
          destruct H14 as [[Hseen0 | Hseen1] [Hclower [Hseen1_imp Hseen0_imp]]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1'; exists j; split; [lia|unfold lower; rewrite is_upper_zb_false_gt by lia; rewrite <- Hclower; lia] | intros Hseen0'; inversion Hseen0']]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1'; exists j; split; [lia|unfold lower; rewrite is_upper_zb_false_gt by lia; rewrite <- Hclower; lia] | intros Hseen0'; inversion Hseen0']]]. }
    15: dump_pre_spatial; exact H15.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_4 : p016_count_distinct_characters_entail_wit_3_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H1.
    2: dump_pre_spatial; exact H2.
    3: dump_pre_spatial; exact H3.
    4: dump_pre_spatial; exact H4.
    5: dump_pre_spatial; exact H5.
    6: dump_pre_spatial; exact H6.
    7: dump_pre_spatial; exact H7.
    8: dump_pre_spatial; exact H8.
    9: dump_pre_spatial; exact H9.
    10: dump_pre_spatial; exact H10.
    11: dump_pre_spatial; exact H11.
    12: dump_pre_spatial; lia.
    13: dump_pre_spatial; lia.
    14: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth j (l ++ 0 :: nil) 0 = Znth j l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc in H.
          unfold lower_seen_state in H14.
          destruct H14 as [[Hseen0 | Hseen1] [Hclower [Hseen1_imp Hseen0_imp]]].
          - split; [left; reflexivity | split; [exact Hclower | split; [intros Hseen1'; inversion Hseen1' | intros Hseen0' k Hk; assert (Hkcases: k = j \/ (0 <= k < j)) by lia; destruct Hkcases as [Hkeq | Hklt]; [subst k; unfold lower; rewrite is_upper_zb_false_gt by lia; rewrite <- Hclower; rewrite Hc in H; auto | apply Hseen0_imp; auto]]]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1' k Hk; assert (Hkcases: k = j \/ (0 <= k < j)) by lia; destruct Hkcases as [Hkeq | Hklt]; [subst k; unfold lower; rewrite is_upper_zb_false_gt by lia; rewrite <- Hclower; rewrite Hc in H; auto | apply Hseen1_imp; auto] | intros Hseen0'; inversion Hseen0']]]. }
    15: dump_pre_spatial; exact H15.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_5 : p016_count_distinct_characters_entail_wit_3_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H1.
    2: dump_pre_spatial; exact H2.
    3: dump_pre_spatial; exact H3.
    4: dump_pre_spatial; exact H4.
    5: dump_pre_spatial; exact H5.
    6: dump_pre_spatial; exact H6.
    7: dump_pre_spatial; exact H7.
    8: dump_pre_spatial; exact H8.
    9: dump_pre_spatial; exact H9.
    10: dump_pre_spatial; exact H10.
    11: dump_pre_spatial; exact H11.
    12: dump_pre_spatial; lia.
    13: dump_pre_spatial; lia.
    14: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth j (l ++ 0 :: nil) 0 = Znth j l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc in H.
          unfold lower_seen_state in H14.
          destruct H14 as [[Hseen0 | Hseen1] [Hclower [Hseen1_imp Hseen0_imp]]].
          - split; [left; reflexivity | split; [exact Hclower | split; [intros Hseen1'; inversion Hseen1' | intros Hseen0' k Hk; assert (Hkcases: k = j \/ (0 <= k < j)) by lia; destruct Hkcases as [Hkeq | Hklt]; [subst k; unfold lower; rewrite is_upper_zb_false_lt by lia; rewrite <- Hclower; rewrite Hc in H; auto | apply Hseen0_imp; auto]]]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1' k Hk; assert (Hkcases: k = j \/ (0 <= k < j)) by lia; destruct Hkcases as [Hkeq | Hklt]; [subst k; unfold lower; rewrite is_upper_zb_false_lt by lia; rewrite <- Hclower; rewrite Hc in H; auto | apply Hseen1_imp; auto] | intros Hseen0'; inversion Hseen0']]]. }
    15: dump_pre_spatial; exact H15.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_6 : p016_count_distinct_characters_entail_wit_3_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H1.
    2: dump_pre_spatial; exact H2.
    3: dump_pre_spatial; exact H3.
    4: dump_pre_spatial; exact H4.
    5: dump_pre_spatial; exact H5.
    6: dump_pre_spatial; exact H6.
    7: dump_pre_spatial; exact H7.
    8: dump_pre_spatial; exact H8.
    9: dump_pre_spatial; exact H9.
    10: dump_pre_spatial; exact H10.
    11: dump_pre_spatial; exact H11.
    12: dump_pre_spatial; lia.
    13: dump_pre_spatial; lia.
    14: { dump_pre_spatial.
          unfold lower_seen_state.
          assert (Hc: Znth j (l ++ 0 :: nil) 0 = Znth j l 0) by (rewrite app_Znth1; [reflexivity|lia]).
          rewrite Hc in H.
          unfold lower_seen_state in H14.
          destruct H14 as [[Hseen0 | Hseen1] [Hclower [Hseen1_imp Hseen0_imp]]].
          - split; [left; reflexivity | split; [exact Hclower | split; [intros Hseen1'; inversion Hseen1' | intros Hseen0' k Hk; assert (Hkcases: k = j \/ (0 <= k < j)) by lia; destruct Hkcases as [Hkeq | Hklt]; [subst k; unfold lower; rewrite is_upper_zb_true by lia; rewrite <- Hclower; rewrite Hc in H; intro Heq; apply H; lia | apply Hseen0_imp; auto]]]].
          - split; [right; reflexivity | split; [exact Hclower | split; [intros Hseen1' k Hk; assert (Hkcases: k = j \/ (0 <= k < j)) by lia; destruct Hkcases as [Hkeq | Hklt]; [subst k; unfold lower; rewrite is_upper_zb_true by lia; rewrite <- Hclower; rewrite Hc in H; intro Heq; apply H; lia | apply Hseen1_imp; auto] | intros Hseen0'; inversion Hseen0']]]. }
    15: dump_pre_spatial; exact H15.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_1 : p016_count_distinct_characters_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H2.
    2: dump_pre_spatial; exact H3.
    3: dump_pre_spatial; exact H4.
    4: dump_pre_spatial; exact H5.
    5: dump_pre_spatial; exact H6.
    6: dump_pre_spatial; lia.
    7: dump_pre_spatial; lia.
    8: dump_pre_spatial; lia.
    9: dump_pre_spatial; lia.
    10: dump_pre_spatial; exact H7.
    11: dump_pre_spatial; exact H15.
    12: dump_pre_spatial; exact H0.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_2 : p016_count_distinct_characters_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: dump_pre_spatial; exact H1.
    2: dump_pre_spatial; exact H2.
    3: dump_pre_spatial; exact H3.
    4: dump_pre_spatial; exact H4.
    5: dump_pre_spatial; exact H5.
    6: dump_pre_spatial; lia.
    7: dump_pre_spatial; lia.
    8: dump_pre_spatial; lia.
    9: dump_pre_spatial; lia.
    10: dump_pre_spatial; exact H6.
    11: dump_pre_spatial; exact H7.
Qed.

Lemma proof_of_p016_count_distinct_characters_return_wit_1 : p016_count_distinct_characters_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    1: { dump_pre_spatial.
          unfold problem_16_spec.
          assert (Hi: i = len) by lia.
          subst i.
          rewrite H9.
          unfold count_distinct_lower_upto, distinct_lower_prefix.
          rewrite (sublist_self l len) by (rewrite H2; reflexivity).
          rewrite Zlength_correct.
          reflexivity. }
    2: dump_pre_spatial; exact H10.
Qed.
