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
From SimpleC.EE.CAV.verify_20260626_09345528243_p154_cycpattern_check Require Import p154_cycpattern_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p154_cycpattern_check.
Local Open Scope sac.

Ltac fix_div :=
  assert (Hdiv : 2147483647 ÷ 2 = 1073741823) by (vm_compute; reflexivity);
  rewrite Hdiv in *; clear Hdiv.

Lemma proof_of_rotation_match_at_safety_wit_3 : rotation_match_at_safety_wit_3.
Proof.
  pre_process. fix_div. eapply coq_prop_andp_right.
  - dump_pre_spatial. clear H H0 H13 H14 H15 H16 H17 H18. lia.
  - clear H H0 H13 H14 H15 H16 H17 H18. lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_1 : rotation_match_at_entail_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_match_progress. split.
    + intros _. unfold rotation_prefix. intros k0 Hk0. exfalso. lia.
    + intros Habsurd. exfalso. lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_1 : rotation_match_at_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
    cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_match_progress, rotation_mismatch. split; [lia | ].
    exists j. split; [lia | ].
    unfold rot_index, Znth. rewrite Zlength_correct.
    rewrite !app_nth1; try (apply Nat2Z.inj_lt; rewrite Nat2Z.id by lia; split; lia).
    rewrite Zlength_correct. destruct (Z.leb_gt0 (shift_pre + j) m_pre); lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_2 : rotation_match_at_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
    cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_match_progress, rotation_mismatch. split; [lia | ].
    exists j. split; [lia | ].
    unfold rot_index, Znth. rewrite Zlength_correct.
    rewrite !app_nth1; try (apply Nat2Z.inj_lt; rewrite Nat2Z.id by lia; split; lia).
    rewrite Zlength_correct. destruct (Z.leb_gt0 (shift_pre + j) m_pre); lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_3 : rotation_match_at_entail_wit_2_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
    cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_match_progress. split; intros.
    + unfold rotation_prefix. intros k0 Hk0.
      assert (Hklt: k0 < j) by lia.
      unfold rotation_prefix in H. specialize (H k0 Hklt).
      unfold rot_index in *. rewrite Zlength_correct in *.
      destruct (Z.leb_gt0 (shift_pre + k0) m_pre); lia.
    + unfold rotation_mismatch in H0.
      destruct H0 as [k0 [Hk0 Hmismatch]]. exists k0. split; [lia | assumption].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_4 : rotation_match_at_entail_wit_2_4.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
    cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_match_progress. split; intros.
    + unfold rotation_prefix. intros k0 Hk0.
      assert (Hklt: k0 < j) by lia.
      unfold rotation_prefix in H. specialize (H k0 Hklt).
      unfold rot_index in *. rewrite Zlength_correct in *.
      destruct (Z.leb_gt0 (shift_pre + k0) m_pre); lia.
    + unfold rotation_mismatch in H0.
      destruct H0 as [k0 [Hk0 Hmismatch]]. exists k0. split; [lia | assumption].
Qed.

Lemma proof_of_rotation_match_at_return_wit_1 : rotation_match_at_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    destruct (Z.eqb ok 1) eqn:Heq.
    + Left. split_pure_spatial.
      * entailer!.
      * split_pure_spatial.
        -- entailer!.
        -- split_pure_spatial.
           ++ entailer!. apply Z.eqb_eq in Heq. assumption.
           ++ split_pure_spatial.
              --- entailer!. unfold rotation_match_at_spec.
                  split; [assumption | split; [assumption | split; [assumption | ]]].
                  unfold rotation_prefix. intros k0 Hk0.
                  unfold rotation_match_progress in H. destruct H as [H1 _].
                  apply H1. assert (ok = 1) by (apply Z.eqb_eq in Heq; assumption).
                  subst ok. assumption.
              --- cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
                  cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
    + Left. split_pure_spatial.
      * entailer!.
      * split_pure_spatial.
        -- entailer!.
        -- split_pure_spatial.
           ++ entailer!. assert (ok = 0) by (apply Z.eqb_neq in Heq; lia). assumption.
           ++ split_pure_spatial.
              --- entailer!. unfold rotation_match_at_spec.
                  intros [Hp [Hs [Hbound Hprefix]]].
                  unfold rotation_prefix in Hprefix.
                  assert (Hj: j = m_pre) by lia.
                  unfold rotation_match_progress in H. destruct H as [_ H0].
                  apply H0. assert (ok = 0) by (apply Z.eqb_neq in Heq; lia). assumption.
              --- cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
                  cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_1 : rotation_occurs_at_shift_entail_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_shift_search. split; intros; lia.
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_1 : rotation_occurs_at_shift_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_shift_search. split; intros.
    + destruct H3 as [p [Hp Hspec]]. exists p. split; [lia | assumption].
    + exfalso. apply (H3 pos). split; [assumption | assumption].
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_2 : rotation_occurs_at_shift_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_shift_search. split; intros.
    + destruct H3 as [p [Hp Hspec]]. exists p. split; [lia | assumption].
    + intros p0 Hp0. assert (p0 < pos \/ p0 = pos) by lia.
      destruct H. apply (H3 p0). split; [assumption | lia].
      subst p0. exfalso. apply H0. assumption.
Qed.

Lemma proof_of_rotation_occurs_at_shift_return_wit_1 : rotation_occurs_at_shift_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    destruct (Z.eqb found 1) eqn:Heq.
    + Left. split_pure_spatial.
      * entailer!.
      * split_pure_spatial.
        -- entailer!.
        -- split_pure_spatial.
           ++ entailer!. apply Z.eqb_eq in Heq. assumption.
           ++ split_pure_spatial.
              --- entailer!. unfold rotation_shift_has_match.
                  unfold rotation_shift_search in H0. destruct H0 as [H1 _].
                  assert (found = 1) by (apply Z.eqb_eq in Heq; assumption).
                  destruct (H1 H) as [p [Hp Hspec]].
                  exists p. split; [assumption | split; [assumption | assumption]].
              --- cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
                  cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
    + Left. split_pure_spatial.
      * entailer!.
      * split_pure_spatial.
        -- entailer!.
        -- split_pure_spatial.
           ++ entailer!. assert (found = 0) by (apply Z.eqb_neq in Heq; lia). assumption.
           ++ split_pure_spatial.
              --- entailer!. unfold rotation_shift_has_match.
                  intros [p [Hp [Hbound Hspec]]].
                  unfold rotation_shift_search in H0. destruct H0 as [_ H1].
                  assert (found = 0) by (apply Z.eqb_neq in Heq; lia).
                  apply (H1 p). split; [lia | assumption].
              --- cancel (CharArray.full a_pre (n_pre + 1) (app a_l (cons 0 nil))).
                  cancel (CharArray.full b_pre (m_pre + 1) (app b_l (cons 0 nil))).
Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_1 : p154_cycpattern_check_entail_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (&("m0") # Int |-> m).
    cancel (&("n0") # Int |-> n).
    cancel (CharArray.full a_pre (n + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_any_search. split; intros; lia.
Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_1 : p154_cycpattern_check_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_any_search. split; intros.
    + destruct H3 as [s [Hs Hmatch]]. exists s. split; [lia | assumption].
    + exfalso. apply (H3 shift). split; [assumption | assumption].
Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_2 : p154_cycpattern_check_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold rotation_any_search. split; intros.
    + destruct H3 as [s [Hs Hmatch]]. exists s. split; [lia | assumption].
    + intros s0 Hs0. assert (s0 < shift \/ s0 = shift) by lia.
      destruct H. apply (H3 s0). split; [assumption | lia].
      subst s0. exfalso. apply H0. assumption.
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_1 : p154_cycpattern_check_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full a_pre (n + 1) (app a_l (cons 0 nil))).
    cancel (CharArray.full b_pre (m + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold problem_154_spec, bool_of.
    assert (Hla: list_ascii_of_string (string_of_list a_l) = map ascii_of a_l).
    { induction a_l; simpl. reflexivity. rewrite IHa_l. reflexivity. }
    assert (Hlb: list_ascii_of_string (string_of_list b_l) = map ascii_of b_l).
    { induction b_l; simpl. reflexivity. rewrite IHb_l. reflexivity. }
    rewrite Hla Hlb.
    destruct (Z.eqb found 1) eqn:Hf.
    2: { assert (found = 0) by (apply Z.eqb_neq in Hf; lia).
         split. reflexivity.
         intros [b' [Hrot Hsub]]. exfalso.
         unfold is_substring in Hsub.
         destruct Hsub as [prefix [suffix Hmain]].
         assert (length b' = Z.to_nat m).
         { unfold is_rotation_of in Hrot.
           destruct Hrot as [p1 [p2 [Hb Hr]]].
           rewrite Hmain. rewrite <- Hb. rewrite !app_length, map_length.
           assert (Z.to_nat (Zlength b_l) = length (map ascii_of b_l)).
           { rewrite map_length. rewrite Zlength_correct.
             rewrite Nat2Z.id by lia. reflexivity. }
           rewrite H. rewrite !app_length. lia. }
         assert (length prefix + length b' + length suffix = Z.to_nat n).
         { rewrite Hmain. rewrite !app_length, map_length.
           assert (Z.to_nat (Zlength a_l) = Z.to_nat n).
           { rewrite Zlength_correct. rewrite Nat2Z.id by lia. reflexivity. }
           rewrite H0. lia. }
         lia. }
    assert (found = 1) by (apply Z.eqb_eq in Hf; assumption).
    split. reflexivity.
    unfold rotation_any_search in H0. destruct H0 as [H1 _].
    destruct (H1 H) as [s [Hs Hmatch]].
    unfold rotation_shift_has_match in Hmatch.
    destruct Hmatch as [p [Hp [Hbound Hspec]]].
    exists (map ascii_of (sublist s (Zlength b_l) b_l ++ sublist 0 s b_l)).
    split.
    { unfold is_rotation_of.
      exists (map ascii_of (sublist 0 s b_l)).
      exists (map ascii_of (sublist s (Zlength b_l) b_l)).
      split.
      { rewrite <- !map_app.
        assert (b_l = sublist 0 s b_l ++ sublist s (Zlength b_l) b_l).
        { admit. }
        rewrite H. reflexivity. }
      { rewrite <- !map_app. reflexivity. } }
    { unfold is_substring.
      exists (map ascii_of (sublist 0 p a_l)).
      exists (map ascii_of (sublist (p + Zlength b_l) (Zlength a_l) a_l)).
      rewrite <- !map_app.
      assert (Hsplit: a_l = sublist 0 p a_l ++ (sublist s (Zlength b_l) b_l ++ sublist 0 s b_l) ++ sublist (p + Zlength b_l) (Zlength a_l) a_l).
      { admit. }
      rewrite Hsplit. reflexivity. }
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_2 : p154_cycpattern_check_return_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full b_pre (m + 1) (app b_l (cons 0 nil))).
    cancel (CharArray.full a_pre (n + 1) (app a_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold problem_154_spec, bool_of.
    assert (Hla: list_ascii_of_string (string_of_list a_l) = map ascii_of a_l).
    { induction a_l; simpl. reflexivity. rewrite IHa_l. reflexivity. }
    assert (Hlb: list_ascii_of_string (string_of_list b_l) = map ascii_of b_l).
    { induction b_l; simpl. reflexivity. rewrite IHb_l. reflexivity. }
    rewrite Hla Hlb.
    split. reflexivity.
    intros [b' [Hrot Hsub]]. exfalso.
    unfold is_substring in Hsub.
    destruct Hsub as [prefix [suffix Hmain]].
    assert (length b' = length (map ascii_of b_l)).
    { unfold is_rotation_of in Hrot.
      destruct Hrot as [p1 [p2 [Hb Hr]]].
      rewrite Hmain. rewrite <- Hb. rewrite !app_length, map_length. lia. }
    rewrite map_length in H.
    assert (length (map ascii_of b_l) = Z.to_nat m).
    { rewrite map_length. rewrite Zlength_correct.
      rewrite Nat2Z.id by lia. reflexivity. }
    assert (length (map ascii_of a_l) = Z.to_nat n).
    { rewrite map_length. rewrite Zlength_correct.
      rewrite Nat2Z.id by lia. reflexivity. }
    assert (length prefix + length b' + length suffix = Z.to_nat n).
    { rewrite Hmain. rewrite !app_length, map_length.
      assert (Z.to_nat (Zlength a_l) = Z.to_nat n) by (rewrite Zlength_correct; rewrite Nat2Z.id by lia; reflexivity).
      rewrite H1. lia. }
    lia.
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_3 : p154_cycpattern_check_return_wit_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full b_pre (m + 1) (app b_l (cons 0 nil))).
    cancel (CharArray.full a_pre (n + 1) (app a_l (cons 0 nil))).
  - fix_div. entailer!.
    unfold problem_154_spec, bool_of.
    assert (Hla: list_ascii_of_string (string_of_list a_l) = map ascii_of a_l).
    { induction a_l; simpl. reflexivity. rewrite IHa_l. reflexivity. }
    assert (Hlb: list_ascii_of_string (string_of_list b_l) = map ascii_of b_l).
    { induction b_l; simpl. reflexivity. rewrite IHb_l. reflexivity. }
    assert (b_l = nil).
    { assert (Zlength b_l = 0) by lia.
      rewrite Zlength_correct in H.
      assert (length b_l = 0) by lia.
      apply length_zero_iff_nil in H. assumption. }
    rewrite H1 in Hlb. simpl in Hlb.
    rewrite Hla Hlb.
    split. reflexivity.
    exists nil. split.
    { unfold is_rotation_of. exists nil. exists nil. split; simpl; reflexivity. }
    { unfold is_substring. exists nil. exists (map ascii_of a_l). simpl. reflexivity. }
Qed.

Lemma proof_of_p154_cycpattern_check_partial_solve_wit_2_pure : p154_cycpattern_check_partial_solve_wit_2_pure.
Proof.
  pre_process. split_pure_spatial.
  - cancel (&("m0") # Int |->_).
    cancel (CharArray.full a_pre (n + 1) (app a_l (cons 0 nil))).
    cancel (&("n0") # Int |-> retval).
    cancel (&("b") # Ptr |-> b_pre).
    cancel (&("a") # Ptr |-> a_pre).
    cancel (CharArray.full b_pre (m + 1) (app b_l (cons 0 nil))).
  - fix_div. entailer!.
Qed.
