Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.
Require Import Lia.
From AUXLib Require Import ListLib int_auto.
Require Import string_bridge.
Require Import p154_cycpattern_check.
From SimpleC.SL Require Import IntLib.
Local Open Scope Z_scope.
Local Open Scope list.

Lemma rotation_match_progress_init :
  forall (pos shift : Z) (a b : list Z),
  rotation_match_progress pos shift 0 1 a b.
Proof.
  intros. unfold rotation_match_progress, rotation_prefix, rotation_mismatch.
  split.
  - intros _. intros k0 Hk0. exfalso. lia.
  - intros H1. exfalso. lia.
Qed.

Lemma rotation_match_progress_match_step :
  forall (pos shift j : Z) (a b : list Z),
  0 <= j < Zlength b ->
  Znth (pos + j) a 0 = Znth (rot_index shift j (Zlength b)) b 0 ->
  rotation_match_progress pos shift j 1 a b ->
  rotation_match_progress pos shift (j + 1) 1 a b.
Proof.
  intros. unfold rotation_match_progress, rotation_prefix in *.
  split; [intros _ | intros; exfalso; lia].
  destruct H1 as [Hpref _].
  intros k Hk.
  assert (H4: k = j \/ 0 <= k < j) by lia.
  destruct H4; [subst k; auto | apply Hpref; auto; reflexivity].
Qed.

Lemma rotation_match_progress_mismatch_step :
  forall (pos shift j : Z) (a b : list Z),
  0 <= j < Zlength b ->
  Znth (pos + j) a 0 <> Znth (rot_index shift j (Zlength b)) b 0 ->
  rotation_match_progress pos shift j 0 a b ->
  rotation_match_progress pos shift (j + 1) 0 a b.
Proof.
  intros. unfold rotation_match_progress in *.
  split; [intros; exfalso; lia | intros _].
  unfold rotation_mismatch in *. destruct H1 as [_ Hmis].
  destruct (Hmis eq_refl) as [k [Hk Hneq]].
  exists k. split; [lia | auto].
Qed.

Lemma rotation_match_progress_to_at_spec :
  forall (pos shift : Z) (a b : list Z),
  0 <= pos ->
  0 <= shift < Zlength b ->
  pos + Zlength b <= Zlength a ->
  rotation_match_progress pos shift (Zlength b) 1 a b ->
  rotation_match_at_spec pos shift a b.
Proof.
  intros. unfold rotation_match_at_spec, rotation_match_progress, rotation_prefix in *.
  split; [auto | split; [auto | split; [auto |]]].
  destruct H2 as [Hpref _]. apply Hpref. reflexivity.
Qed.

Lemma rotation_shift_search_init :
  forall (shift : Z) (a b : list Z),
  0 <= shift < Zlength b ->
  rotation_shift_search shift 0 0 a b.
Proof.
  intros. unfold rotation_shift_search.
  split; [intros; exfalso; lia | intros p Hp].
  unfold rotation_match_at_spec. intros. exfalso. lia.
Qed.

Lemma rotation_shift_search_step_match :
  forall (shift pos : Z) (a b : list Z),
  rotation_match_at_spec pos shift a b ->
  rotation_shift_search shift pos 0 a b ->
  rotation_shift_search shift (pos + 1) 1 a b.
Proof.
  intros. unfold rotation_shift_search in *.
  split; [intros _ | intros; exfalso; lia].
  exists pos. split.
  - unfold rotation_match_at_spec in H. destruct H as [Hpos _]. lia.
  - auto.
Qed.

Lemma rotation_shift_search_step_no_match :
  forall (shift pos : Z) (a b : list Z),
  ~ rotation_match_at_spec pos shift a b ->
  rotation_shift_search shift pos 0 a b ->
  rotation_shift_search shift (pos + 1) 0 a b.
Proof.
  intros. unfold rotation_shift_search in *.
  split; [intros; exfalso; lia | intros _ p Hp].
  destruct H0 as [_ H0].
  assert (H3: p = pos \/ p < pos) by lia.
  destruct H3.
  - subst p. assumption.
  - apply H0; lia.
Qed.

Lemma rotation_shift_has_match_intro :
  forall (pos shift : Z) (a b : list Z),
  0 <= pos ->
  pos + Zlength b <= Zlength a ->
  rotation_match_at_spec pos shift a b ->
  rotation_shift_has_match shift a b.
Proof.
  intros. unfold rotation_shift_has_match.
  exists pos. split; [auto | split; [auto | auto]].
Qed.

Lemma rotation_shift_has_match_bounds :
  forall (shift : Z) (a b : list Z),
  rotation_shift_has_match shift a b ->
  0 <= shift < Zlength b.
Proof.
  intros. unfold rotation_shift_has_match, rotation_match_at_spec in H.
  destruct H as [p [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]]].
  auto.
Qed.

Lemma Zquot2_lt :
  forall (n : Z), 0 < n -> n ÷ 2 < n.
Proof.
  intros. assert (2 * (n ÷ 2) <= n) by (apply Z.mul_quot_le; lia). lia.
Qed.

Lemma int_max_div2_bound :
  forall (INT_MAX m : Z), 0 <= m -> m < INT_MAX ÷ 2 -> m < INT_MAX.
Proof.
  intros.
  assert (0 < INT_MAX).
  { destruct (Z_lt_dec 0 INT_MAX); auto.
    assert (INT_MAX <= 0) by lia.
    assert (INT_MAX ÷ 2 <= 0).
    { assert (2 * (INT_MAX ÷ 2) <= INT_MAX) by (apply Z.mul_quot_le; lia). lia. }
    lia. }
  apply Z.lt_trans with (INT_MAX ÷ 2).
  - auto.
  - apply Zquot2_lt. lia.
Qed.

Lemma rotation_any_search_init :
  forall (a b : list Z),
  rotation_any_search 0 0 a b.
Proof.
  intros. unfold rotation_any_search.
  split; [intros; exfalso; lia | intros s Hs].
  unfold rotation_shift_has_match in *. intros p Hp.
  destruct Hp as [Hp1 [Hp2 Hp3]].
  exfalso. lia.
Qed.

Lemma rotation_any_search_step_match :
  forall (shift : Z) (a b : list Z),
  0 <= shift ->
  rotation_shift_has_match shift a b ->
  rotation_any_search (shift + 1) 1 a b.
Proof.
  intros. unfold rotation_any_search.
  split; [intros _ | intros; exfalso; lia].
  exists shift. split; [lia | auto].
Qed.

Lemma rotation_any_search_step_no_match :
  forall (shift : Z) (a b : list Z),
  0 <= shift ->
  ~ rotation_shift_has_match shift a b ->
  rotation_any_search shift 0 a b ->
  rotation_any_search (shift + 1) 0 a b.
Proof.
  intros. unfold rotation_any_search in *.
  split; [intros; exfalso; lia | intros _ s Hs].
  destruct H1 as [_ H1].
  assert (H4: s = shift \/ s < shift) by lia.
  destruct H4.
  - subst s. assumption.
  - apply H1; lia.
Qed.

Lemma rotation_any_search_step_found :
  forall (shift : Z) (a b : list Z),
  rotation_any_search shift 1 a b ->
  rotation_any_search (shift + 1) 1 a b.
Proof.
  intros. unfold rotation_any_search in *.
  destruct H as [H _].
  split; [intros _ | intros; exfalso; lia].
  destruct (H eq_refl) as [s [Hs Hm]].
  exists s. split; [lia | auto].
Qed.

Lemma rotation_shift_search_step_found :
  forall (shift pos : Z) (a b : list Z),
  rotation_shift_search shift pos 1 a b ->
  rotation_shift_search shift (pos + 1) 1 a b.
Proof.
  intros. unfold rotation_shift_search in *.
  destruct H as [H _].
  split; [intros _ | intros; exfalso; lia].
  destruct (H eq_refl) as [p [Hp Hm]].
  exists p. split; [lia | auto].
Qed.

Lemma rotation_any_match_intro :
  forall (shift : Z) (a b : list Z),
  0 < Zlength b ->
  shift >= Zlength b ->
  rotation_any_search shift 1 a b ->
  rotation_any_match a b.
Proof.
  intros. unfold rotation_any_search, rotation_any_match in *.
  destruct H1 as [H1 _].
  destruct (H1 eq_refl) as [s [Hs Hm]].
  right. exists s. split.
  - apply rotation_shift_has_match_bounds in Hm. lia.
  - auto.
Qed.

Lemma rotation_any_match_elim :
  forall (shift : Z) (a b : list Z),
  0 < Zlength b ->
  shift >= Zlength b ->
  rotation_any_search shift 0 a b ->
  ~ rotation_any_match a b.
Proof.
  intros. unfold rotation_any_search, rotation_any_match in *.
  destruct H1 as [_ H1].
  intros Hm. destruct Hm as [H2 | H2].
  - lia.
  - destruct H2 as [s [Hs Hm2]]. apply (H1 eq_refl s); [lia | exact Hm2].
Qed.

