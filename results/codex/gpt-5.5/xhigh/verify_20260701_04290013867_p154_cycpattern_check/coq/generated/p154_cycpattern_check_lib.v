Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p154_cycpattern_check.

Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma p154_ascii_image_of_string_of_list :
  forall l,
    string_bridge.list_ascii_of_string (string_of_list l) =
    map ascii_of l.
Proof.
  induction l; simpl; auto.
  rewrite IHl; auto.
Qed.

Lemma p154_Zlength_map_ascii :
  forall l, Zlength (map ascii_of l) = Zlength l.
Proof.
  intros; rewrite !Zlength_correct, map_length; auto.
Qed.

Lemma p154_Znth_map_ascii :
  forall l i,
    Znth i (map ascii_of l) (ascii_of 0) = ascii_of (Znth i l 0).
Proof.
  intros; unfold Znth; rewrite map_nth; auto.
Qed.

Lemma p154_ascii_of_inj_range :
  forall x y,
    0 <= x < 256 ->
    0 <= y < 256 ->
    ascii_of x = ascii_of y ->
    x = y.
Proof.
  intros x y Hx Hy Heq.
  unfold ascii_of in Heq.
  apply (f_equal nat_of_ascii) in Heq.
  rewrite !nat_ascii_embedding in Heq by lia.
  lia.
Qed.

Lemma p154_ascii_range_sublist :
  forall l lo hi,
    ascii_range l ->
    0 <= lo <= hi ->
    hi <= Zlength l ->
    ascii_range (sublist lo hi l).
Proof.
  unfold ascii_range; intros l lo hi Hr Hlo Hhi i Hi.
  rewrite Zlength_sublist in Hi by lia.
  rewrite Znth_sublist by lia.
  apply Hr; lia.
Qed.

Lemma p154_ascii_range_app :
  forall x y,
    ascii_range x ->
    ascii_range y ->
    ascii_range (x ++ y).
Proof.
  unfold ascii_range; intros x y Hx Hy i Hi.
  rewrite Zlength_app in Hi.
  destruct (Z_lt_dec i (Zlength x)) as [Hleft | Hright].
  - rewrite app_Znth1 by lia.
    apply Hx; lia.
  - rewrite app_Znth2 by lia.
    apply Hy; lia.
Qed.

Lemma p154_map_ascii_inj_range :
  forall x y,
    ascii_range x ->
    ascii_range y ->
    map ascii_of x = map ascii_of y ->
    x = y.
Proof.
  intros x y Hrx Hry Hmap.
  apply (proj2 (list_eq_ext x y 0)).
  split.
  - apply (f_equal (fun l => Zlength l)) in Hmap.
    rewrite !p154_Zlength_map_ascii in Hmap; auto.
  - intros i Hi.
    assert (Hlen: Zlength x = Zlength y).
    {
      apply (f_equal (fun l => Zlength l)) in Hmap.
      rewrite !p154_Zlength_map_ascii in Hmap; auto.
    }
    assert (Hnth:
      Znth i (map ascii_of x) (ascii_of 0) =
      Znth i (map ascii_of y) (ascii_of 0)) by now rewrite Hmap.
    rewrite !p154_Znth_map_ascii in Hnth.
    eapply p154_ascii_of_inj_range.
    + apply Hrx; lia.
    + apply Hry; lia.
    + exact Hnth.
Qed.

Lemma p154_map_ascii_sublist :
  forall l lo hi,
    0 <= lo <= hi ->
    hi <= Zlength l ->
    map ascii_of (sublist lo hi l) =
    sublist lo hi (map ascii_of l).
Proof.
  intros l lo hi Hlo Hhi.
  apply (proj2 (list_eq_ext _ _ (ascii_of 0))).
  split.
  - rewrite p154_Zlength_map_ascii.
    rewrite Zlength_sublist by lia.
    rewrite Zlength_sublist by (rewrite p154_Zlength_map_ascii; lia).
    lia.
  - intros i Hi.
    rewrite p154_Zlength_map_ascii in Hi.
    rewrite Zlength_sublist in Hi by lia.
    rewrite p154_Znth_map_ascii.
    rewrite Znth_sublist by lia.
    rewrite Znth_sublist by lia.
    rewrite p154_Znth_map_ascii.
    replace (i + lo) with (lo + i) by lia.
    auto.
Qed.

Lemma p154_rotation_bytes_ascii_rotation :
  forall b shift,
    0 <= shift < Zlength b ->
    is_rotation_of (map ascii_of (rotation_bytes shift b)) (map ascii_of b).
Proof.
  intros b shift Hshift.
  unfold is_rotation_of, rotation_bytes.
  exists (map ascii_of (sublist 0 shift b)).
  exists (map ascii_of (sublist shift (Zlength b) b)).
  split.
  - rewrite <- map_app.
    rewrite <- (sublist_split 0 (Zlength b) shift b) by lia.
    rewrite sublist_self by auto.
    auto.
  - rewrite map_app; auto.
Qed.

Lemma p154_rotation_match_at_bytes :
  forall a b pos shift,
    rotation_match_at_spec pos shift a b ->
    sublist pos (pos + Zlength b) a = rotation_bytes shift b.
Proof.
  intros a b pos shift Hm.
  unfold rotation_match_at_spec in Hm.
  destruct Hm as [Hpos [[Hshift0 Hshift1] [Hbound Hpref]]].
  unfold rotation_bytes.
  apply (proj2 (list_eq_ext _ _ 0)).
  split.
  - rewrite Zlength_sublist by lia.
    rewrite Zlength_app.
    rewrite Zlength_sublist by lia.
    rewrite Zlength_sublist by lia.
    lia.
  - intros i Hi.
    rewrite Zlength_sublist in Hi by lia.
    rewrite Znth_sublist by lia.
    specialize (Hpref i ltac:(lia)).
    destruct ((shift + i <? Zlength b)%Z) eqn:Hcmp.
    + rewrite app_Znth1 by (rewrite Zlength_sublist by lia; lia).
      rewrite Znth_sublist by lia.
      unfold rot_index in Hpref.
      rewrite Hcmp in Hpref.
      apply Z.ltb_lt in Hcmp.
      replace (i + pos) with (pos + i) by lia.
      replace (i + shift) with (shift + i) by lia.
      exact Hpref.
    + rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
      rewrite Zlength_sublist by lia.
      rewrite Znth_sublist by lia.
      unfold rot_index in Hpref.
      rewrite Hcmp in Hpref.
      apply Z.ltb_ge in Hcmp.
      replace (i + pos) with (pos + i) by lia.
      replace (i - (Zlength b - shift)) with (shift + i - Zlength b) by lia.
      replace (shift + i - Zlength b + 0) with (shift + i - Zlength b) by lia.
      exact Hpref.
Qed.

Lemma p154_rotation_shift_has_match_ascii :
  forall a b shift,
    rotation_shift_has_match shift a b ->
    exists b',
      is_rotation_of b'
        (string_bridge.list_ascii_of_string (string_of_list b)) /\
      is_substring b'
        (string_bridge.list_ascii_of_string (string_of_list a)).
Proof.
  intros a b shift Hhas.
  unfold rotation_shift_has_match in Hhas.
  destruct Hhas as [pos [Hpos [Hbound Hmatch]]].
  pose proof Hmatch as Hmatch_full.
  unfold rotation_match_at_spec in Hmatch.
  destruct Hmatch as [Hpos_match [[Hshift0 Hshift1] [Hmatch_bound Hpref]]].
  exists (map ascii_of (rotation_bytes shift b)).
  rewrite !p154_ascii_image_of_string_of_list.
  split.
  - apply p154_rotation_bytes_ascii_rotation; lia.
  - unfold is_substring.
    exists (map ascii_of (sublist 0 pos a)).
    exists (map ascii_of (sublist (pos + Zlength b) (Zlength a) a)).
    rewrite <- !map_app.
    f_equal.
    rewrite <- (p154_rotation_match_at_bytes a b pos shift Hmatch_full).
    rewrite <- (sublist_split pos (Zlength a) (pos + Zlength b) a) by lia.
    rewrite <- (sublist_split 0 (Zlength a) pos a) by lia.
    rewrite sublist_self by auto.
    auto.
Qed.

Lemma p154_ascii_rotation_substring_to_z_match :
  forall a b b',
    ascii_range a ->
    ascii_range b ->
    is_rotation_of b'
      (string_bridge.list_ascii_of_string (string_of_list b)) ->
    is_substring b'
      (string_bridge.list_ascii_of_string (string_of_list a)) ->
    Zlength b = 0 \/
    exists shift, 0 <= shift < Zlength b /\ rotation_shift_has_match shift a b.
Proof.
  intros a b b' Hra Hrb Hrot Hsub.
  rewrite !p154_ascii_image_of_string_of_list in *.
  destruct Hrot as [p1 [p2 [Hbimg Hb']]].
  destruct Hsub as [pre [suf Haimg]].
  assert (Hm: Zlength b = Zlength p1 + Zlength p2).
  {
    apply (f_equal (fun l => Zlength l)) in Hbimg.
    rewrite p154_Zlength_map_ascii in Hbimg.
    rewrite Zlength_app in Hbimg; exact Hbimg.
  }
  destruct (Z.eq_dec (Zlength b) 0) as [Hzero | Hnonzero].
  { left; exact Hzero. }
  right.
  assert (Hpre_len: 0 <= Zlength pre) by apply Zlength_nonneg.
  assert (Hsuf_len: 0 <= Zlength suf) by apply Zlength_nonneg.
  assert (Hp1_len: 0 <= Zlength p1) by apply Zlength_nonneg.
  assert (Hp2_len: 0 <= Zlength p2) by apply Zlength_nonneg.
  assert (Ha_len:
    Zlength a = Zlength pre + Zlength b + Zlength suf).
  {
    apply (f_equal (fun l => Zlength l)) in Haimg.
    rewrite p154_Zlength_map_ascii in Haimg.
    subst b'.
    repeat rewrite Zlength_app in Haimg.
    lia.
  }
  destruct (Z.eq_dec (Zlength p2) 0) as [Hp2zero | Hp2nz].
  - exists 0.
    split; [lia |].
    unfold rotation_shift_has_match.
    exists (Zlength pre).
    split; [lia |].
    split; [lia |].
    split; [lia |].
    split; [lia |].
    split; [lia |].
    unfold rotation_prefix.
    intros k Hk.
    unfold rot_index.
    replace (0 + k) with k by lia.
    destruct ((k <? Zlength b)%Z) eqn:Hkcmp.
    2:{ apply Z.ltb_ge in Hkcmp; lia. }
    assert (Hb'_eq: b' = map ascii_of b).
    {
      subst b'.
      assert (p2 = []).
      {
        apply Zlength_nil_inv; auto.
      }
      subst p2; simpl.
      rewrite app_nil_r in Hbimg.
      symmetry; exact Hbimg.
    }
    assert (Hmid_ascii:
      map ascii_of (sublist (Zlength pre) (Zlength pre + Zlength b) a) =
      map ascii_of b).
    {
      rewrite <- Hb'_eq.
      rewrite p154_map_ascii_sublist by lia.
      rewrite Haimg.
      replace (Zlength pre + Zlength b) with
        (Zlength (pre ++ b')) by
        (rewrite Zlength_app; rewrite Hb'_eq; rewrite p154_Zlength_map_ascii; lia).
      rewrite sublist_split_app_r with (len := Zlength pre) by
        (rewrite ?Zlength_app; rewrite ?Hb'_eq; rewrite ?p154_Zlength_map_ascii; lia).
      replace (Zlength pre - Zlength pre) with 0 by lia.
      replace (Zlength pre + Zlength b - Zlength pre) with (Zlength b) by lia.
      replace (Zlength (pre ++ b') - Zlength pre) with (Zlength b') by
        (rewrite Zlength_app; lia).
      replace (Zlength b) with (Zlength b') by
        (rewrite Hb'_eq, p154_Zlength_map_ascii; lia).
      rewrite (sublist_app_exact1 b' suf); auto.
    }
    assert (Hmid_z:
      sublist (Zlength pre) (Zlength pre + Zlength b) a = b).
    {
      eapply p154_map_ascii_inj_range.
      - apply p154_ascii_range_sublist; lia || auto.
      - exact Hrb.
      - exact Hmid_ascii.
    }
    rewrite <- Hmid_z.
    rewrite Znth_sublist by lia.
    replace (k + Zlength pre) with (Zlength pre + k) by lia.
    auto.
  - exists (Zlength p1).
    split; [lia |].
    unfold rotation_shift_has_match.
    exists (Zlength pre).
    split; [lia |].
    split; [lia |].
    split; [lia |].
    split; [lia |].
    split; [lia |].
    unfold rotation_prefix.
    intros k Hk.
    assert (Hp1_ascii:
      p1 = map ascii_of (sublist 0 (Zlength p1) b)).
    {
      symmetry.
      rewrite (p154_map_ascii_sublist b 0 (Zlength p1)) by lia.
      rewrite Hbimg.
      apply sublist_app_exact1.
    }
    assert (Hp2_ascii:
      p2 = map ascii_of (sublist (Zlength p1) (Zlength b) b)).
    {
      symmetry.
      rewrite (p154_map_ascii_sublist b (Zlength p1) (Zlength b)) by lia.
      rewrite Hbimg.
      rewrite sublist_split_app_r with (len := Zlength p1) by lia.
      replace (Zlength p1 - Zlength p1) with 0 by lia.
      replace (Zlength b - Zlength p1) with (Zlength p2) by lia.
      rewrite sublist_self by auto.
      reflexivity.
    }
    assert (Hmid_ascii:
      map ascii_of (sublist (Zlength pre) (Zlength pre + Zlength b) a) =
      map ascii_of
        (rotation_bytes (Zlength p1) b)).
    {
      rewrite p154_map_ascii_sublist by lia.
      rewrite Haimg.
      replace (Zlength pre + Zlength b) with
        (Zlength (pre ++ b')).
      2:{
        rewrite Hb', !Zlength_app; lia.
      }
      rewrite sublist_split_app_r with (len := Zlength pre) by
        (try reflexivity; rewrite ?Zlength_app; pose proof (Zlength_nonneg b'); lia).
      replace (Zlength pre - Zlength pre) with 0 by lia.
      replace (Zlength (pre ++ b') - Zlength pre) with (Zlength b') by
        (rewrite Zlength_app; lia).
      rewrite sublist_app_exact1.
      subst b'.
      unfold rotation_bytes.
      rewrite map_app.
      rewrite Hp2_ascii.
      f_equal.
      exact Hp1_ascii.
    }
    assert (Hmid_z:
      sublist (Zlength pre) (Zlength pre + Zlength b) a =
      rotation_bytes (Zlength p1) b).
    {
      eapply p154_map_ascii_inj_range.
      - apply p154_ascii_range_sublist; lia || auto.
      - unfold rotation_bytes.
        apply p154_ascii_range_app.
        + apply p154_ascii_range_sublist; lia || auto.
        + apply p154_ascii_range_sublist; lia || auto.
      - exact Hmid_ascii.
    }
    + replace (Znth (Zlength pre + k) a 0) with
        (Znth k (sublist (Zlength pre) (Zlength pre + Zlength b) a) 0).
      2:{
        rewrite Znth_sublist by lia.
        replace (k + Zlength pre) with (Zlength pre + k) by lia.
        reflexivity.
      }
      rewrite Hmid_z.
      unfold rotation_bytes.
      destruct ((Zlength p1 + k <? Zlength b)%Z) eqn:Hcmp.
      * rewrite app_Znth1 by (rewrite Zlength_sublist by lia; lia).
        rewrite Znth_sublist by lia.
        unfold rot_index; rewrite Hcmp.
        apply Z.ltb_lt in Hcmp.
        replace (k + Zlength p1) with (Zlength p1 + k) by lia.
        auto.
      * rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
        rewrite Zlength_sublist by lia.
        rewrite Znth_sublist by lia.
        unfold rot_index; rewrite Hcmp.
        apply Z.ltb_ge in Hcmp.
        replace (k - (Zlength b - Zlength p1)) with
          (Zlength p1 + k - Zlength b) by lia.
        replace (Zlength p1 + k - Zlength b + 0) with
          (Zlength p1 + k - Zlength b) by lia.
        auto.
Qed.

Lemma p154_problem_spec_from_match :
  forall a b out,
    out = 1 ->
    (exists shift, 0 <= shift < Zlength b /\ rotation_shift_has_match shift a b) ->
    problem_154_spec a b out.
Proof.
  intros a b out Hout [shift [_ Hhas]].
  subst out.
  unfold problem_154_spec, bool_of.
  rewrite Z.eqb_refl.
  split; intros _.
  - eapply p154_rotation_shift_has_match_ascii; eauto.
  - auto.
Qed.

Lemma p154_problem_spec_no_match :
  forall a b out,
    ascii_range a ->
    ascii_range b ->
    out = 0 ->
    Zlength b <> 0 ->
    (forall shift, 0 <= shift < Zlength b -> ~ rotation_shift_has_match shift a b) ->
    problem_154_spec a b out.
Proof.
  intros a b out Hra Hrb Hout Hbnonzero Hnone.
  subst out.
  unfold problem_154_spec, bool_of.
  change (Z.eqb 0 1) with false.
  split; intros H.
  - discriminate.
  - destruct H as [b' [Hrot Hsub]].
    pose proof (p154_ascii_rotation_substring_to_z_match a b b' Hra Hrb Hrot Hsub)
      as [Hzero | [shift [Hshift Hhas]]].
    + lia.
    + exfalso; exact (Hnone shift Hshift Hhas).
Qed.

Lemma p154_problem_spec_empty_pattern :
  forall a b out,
    out = 1 ->
    Zlength b = 0 ->
    problem_154_spec a b out.
Proof.
  intros a b out Hout Hb.
  subst out.
  unfold problem_154_spec, bool_of.
  rewrite Z.eqb_refl.
  split; intros _.
  - exists [].
    split.
    + unfold is_rotation_of.
      exists [], [].
      split; simpl; auto.
      rewrite p154_ascii_image_of_string_of_list.
      assert (b = []) by (apply Zlength_nil_inv; auto).
      subst; auto.
    + unfold is_substring.
      exists [], (string_bridge.list_ascii_of_string (string_of_list a)).
      simpl; auto.
  - auto.
Qed.
