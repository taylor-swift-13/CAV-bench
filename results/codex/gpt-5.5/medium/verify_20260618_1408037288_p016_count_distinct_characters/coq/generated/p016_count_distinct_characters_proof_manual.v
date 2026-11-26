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
From SimpleC.EE.CAV.verify_20260618_1408037288_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p016_count_distinct_characters.
From SimpleC.EE.CAV.verify_20260618_1408037288_p016_count_distinct_characters Require Import p016_count_distinct_characters_lib.
Local Open Scope sac.

Lemma proof_of_p016_count_distinct_characters_entail_wit_1 : p016_count_distinct_characters_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel ((( &("n")) # Int |-> len)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold count_distinct_lower_upto, distinct_lower_prefix.
      simpl. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_1 : p016_count_distinct_characters_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower, is_upper_zb.
      replace (65 <=? Znth i l 0) with true by (symmetry; apply Z.leb_le; lia).
      replace (Znth i l 0 <=? 90) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower_seen_state; repeat split.
      * left; reflexivity.
      * unfold lower, is_upper_zb.
        replace (65 <=? Znth i l 0) with true by (symmetry; apply Z.leb_le; lia).
        replace (Znth i l 0 <=? 90) with true by (symmetry; apply Z.leb_le; lia).
        reflexivity.
      * intros Hbad; lia.
      * intros _ k Hk; lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_2 : p016_count_distinct_characters_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower, is_upper_zb.
      replace (65 <=? Znth i l 0) with false by (symmetry; apply Z.leb_gt; lia).
      reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower_seen_state; repeat split.
      * left; reflexivity.
      * unfold lower, is_upper_zb.
        replace (65 <=? Znth i l 0) with false by (symmetry; apply Z.leb_gt; lia).
        reflexivity.
      * intros Hbad; lia.
      * intros _ k Hk; lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_3 : p016_count_distinct_characters_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower, is_upper_zb.
      replace (65 <=? Znth i l 0) with true by (symmetry; apply Z.leb_le; lia).
      replace (Znth i l 0 <=? 90) with false by (symmetry; apply Z.leb_gt; lia).
      reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower_seen_state; repeat split.
      * left; reflexivity.
      * unfold lower, is_upper_zb.
        replace (65 <=? Znth i l 0) with true by (symmetry; apply Z.leb_le; lia).
        replace (Znth i l 0 <=? 90) with false by (symmetry; apply Z.leb_gt; lia).
        reflexivity.
      * intros Hbad; lia.
      * intros _ k Hk; lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_1 : p016_count_distinct_characters_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower, is_upper_zb.
      replace (65 <=? Znth j l 0) with true by (symmetry; apply Z.leb_le; lia).
      replace (Znth j l 0 <=? 90) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_2 : p016_count_distinct_characters_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower, is_upper_zb.
      replace (65 <=? Znth j l 0) with false by (symmetry; apply Z.leb_gt; lia).
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_3 : p016_count_distinct_characters_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite app_Znth1 in * by lia.
      unfold lower, is_upper_zb.
      replace (65 <=? Znth j l 0) with true by (symmetry; apply Z.leb_le; lia).
      replace (Znth j l 0 <=? 90) with false by (symmetry; apply Z.leb_gt; lia).
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_5_1 : p016_count_distinct_characters_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hs : lower_seen_state j i l c seen,
        Hd : d = c,
        Hdl : d = lower (Znth j l 0) |- _ =>
          unfold lower_seen_state in Hs |- *;
          destruct Hs as [_ [Hc [_ _]]];
          repeat split;
          [right; reflexivity
          | exact Hc
          | intros _; exists j; split; [lia | rewrite <- Hdl; exact Hd]
          | intros Hbad; lia]
      end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_5_2 : p016_count_distinct_characters_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hs : lower_seen_state j i l c seen,
        Hneq : d <> c,
        Hdl : d = lower (Znth j l 0) |- _ =>
          unfold lower_seen_state in Hs |- *;
          destruct Hs as [Hseen [Hc [Hone Hzero]]];
          repeat split;
          [exact Hseen
          | exact Hc
          | intros Hseen1;
            destruct (Hone Hseen1) as [k [Hk Hk_eq]];
            exists k; split; [lia | exact Hk_eq]
          | intros Hseen0 k Hk;
            destruct (Z_lt_ge_dec k j) as [Hlt | Hge];
            [apply Hzero; [exact Hseen0 | lia]
            | assert (k = j) by lia; subst k; rewrite <- Hdl; exact Hneq]]
      end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_6 : p016_count_distinct_characters_entail_wit_6.
Proof.
  pre_process.
  assert (j = i) by lia. subst j.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_7_1 : p016_count_distinct_characters_entail_wit_7_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : count = count_distinct_lower_upto i l |- _ => rewrite Hcount
      end.
      rewrite count_distinct_lower_upto_succ_new; [lia | lia |].
      match goal with
      | Hs : lower_seen_state i i l ?c ?seen |- _ =>
          assert (Hzero_seen : seen = 0) by lia;
          unfold lower_seen_state in Hs;
          destruct Hs as [_ [Hc [_ Hnone]]];
          intros k Hk;
          specialize (Hnone Hzero_seen k Hk);
          rewrite Hc in Hnone;
          exact Hnone
      end.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_7_2 : p016_count_distinct_characters_entail_wit_7_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : count = count_distinct_lower_upto i l |- _ => rewrite Hcount
      end.
      rewrite count_distinct_lower_upto_succ_seen; [reflexivity | lia |].
      match goal with
      | Hs : lower_seen_state i i l ?c ?seen |- _ =>
          assert (Hnz_seen : seen <> 0) by lia;
          unfold lower_seen_state in Hs;
          destruct Hs as [Hseen [Hc [Hex _]]];
          destruct Hseen as [Hzero_seen | Hone_seen];
          [contradiction |];
          destruct (Hex Hone_seen) as [k [Hk Hk_eq]];
          exists k; split; [exact Hk | rewrite <- Hc; exact Hk_eq]
      end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p016_count_distinct_characters_return_wit_1 : p016_count_distinct_characters_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia. subst i.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      eapply count_distinct_lower_upto_full_spec; eauto; lia.
    + dump_pre_spatial. assumption.
Qed.
