Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Require Import p051_remove_vowels.
Require Import string_bridge.

Import ListNotations.

Lemma firstn_S_nth : forall (A : Type) (n : nat) (l : list A) (d : A),
  (n < length l)%nat ->
  firstn (S n) l = app (firstn n l) (nth n l d :: nil).
Proof.
  induction n as [| n IH]; intros l d H.
  - destruct l; simpl in *; try lia. reflexivity.
  - destruct l; simpl in *; try lia. f_equal. apply IH. lia.
Qed.

Lemma remove_vowels_list_app : forall l1 l2,
  remove_vowels_list (app l1 l2) = app (remove_vowels_list l1) (remove_vowels_list l2).
Proof.
  induction l1 as [| c l1 IH]; intros l2; simpl.
  - reflexivity.
  - destruct (is_vowel c); simpl; rewrite IH; reflexivity.
Qed.

Lemma remove_vowels_list_singleton : forall c,
  remove_vowels_list (c :: nil) = if is_vowel c then nil else (c :: nil).
Proof.
  intros c. reflexivity.
Qed.

Lemma remove_vowels_prefix_step : forall i l,
  0 <= i < Zlength l ->
  remove_vowels_prefix (i + 1) l =
    if is_vowel (Znth i l 0)
    then remove_vowels_prefix i l
    else app (remove_vowels_prefix i l) (Znth i l 0 :: nil).
Proof.
  intros i l Hi.
  unfold remove_vowels_prefix.
  assert (Hn : Z.to_nat (i + 1) = S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia).
  rewrite Hn.
  assert (Hlen : (Z.to_nat i < length l)%nat).
  { rewrite Zlength_correct in Hi.
    assert (H1 : 0 <= i) by lia.
    assert (H2 : 0 <= Z.of_nat (length l)) by lia.
    assert (H3 : i < Z.of_nat (length l)) by lia.
    pose proof (proj1 (Z2Nat.inj_lt i (Z.of_nat (length l)) H1 H2) H3) as H.
    rewrite Nat2Z.id in H. exact H. }
  rewrite (firstn_S_nth _ (Z.to_nat i) l 0) by auto.
  replace (nth (Z.to_nat i) l 0) with (Znth i l 0) by reflexivity.
  rewrite remove_vowels_list_app.
  rewrite remove_vowels_list_singleton.
  destruct (is_vowel (Znth i l 0)); simpl; try rewrite app_nil_r; reflexivity.
Qed.

Lemma remove_vowels_prefix_step_vowel : forall i l,
  0 <= i < Zlength l ->
  is_vowel (Znth i l 0) = true ->
  remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l.
Proof.
  intros. rewrite remove_vowels_prefix_step by lia. rewrite H0. reflexivity.
Qed.

Lemma remove_vowels_prefix_step_consonant : forall i l,
  0 <= i < Zlength l ->
  is_vowel (Znth i l 0) = false ->
  remove_vowels_prefix (i + 1) l = app (remove_vowels_prefix i l) (Znth i l 0 :: nil).
Proof.
  intros. rewrite remove_vowels_prefix_step by lia. rewrite H0. reflexivity.
Qed.

Lemma remove_vowels_prefix_full : forall l,
  remove_vowels_prefix (Zlength l) l = remove_vowels_list l.
Proof.
  intros. unfold remove_vowels_prefix.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  rewrite firstn_all.
  reflexivity.
Qed.

Lemma signed_last_nbits_8_char : forall c,
  0 <= c <= 127 -> signed_last_nbits c 8 = c.
Proof.
  intros. apply signed_last_nbits_eq; [lia |].
  split; lia.
Qed.

Lemma is_vowel_nat_ascii : forall c,
  0 <= c <= 127 ->
  is_vowel_nat (ascii_of c) = is_vowel c.
Proof.
  intros c Hc.
  assert (Hn: (Z.to_nat c < 128)%nat).
  { refine (proj1 (Z2Nat.inj_lt c 128 _ _) _); lia. }
  remember (Z.to_nat c) as n.
  assert (Heq: c = Z.of_nat n) by (subst n; symmetry; apply Z2Nat.id; lia).
  rewrite Heq.
  clear Heqn Heq Hc c.
  do 128 (destruct n as [|n]; [simpl; reflexivity |]).
  exfalso; lia.
Qed.

Lemma char_range_tail : forall c l,
  char_range (c :: l) -> char_range l.
Proof.
  intros c l H i Hi.
  assert (H0: 0 <= (i + 1) < Zlength (c :: l)).
  { rewrite Zlength_cons. lia. }
  specialize (H (i + 1) H0).
  rewrite Znth_cons in H by lia.
  replace (i + 1 - 1) with i in H by lia.
  exact H.
Qed.

Lemma problem_51_spec_remove_vowels_list : forall l,
  char_range l ->
  problem_51_spec l (remove_vowels_list l).
Proof.
  intros l Hrange.
  unfold problem_51_spec.
  induction l as [| c l IH]; simpl.
  - reflexivity.
  - assert (Hc: 0 <= c <= 127).
    { assert (H0: 0 <= 0 < Zlength (c :: l)) by (rewrite Zlength_cons; pose proof (Zlength_nonneg l); lia).
      specialize (Hrange 0 H0).
      rewrite Znth0_cons in Hrange.
      exact Hrange. }
    destruct (is_vowel c) eqn:Hv.
    + simpl. rewrite IH by (apply char_range_tail in Hrange; exact Hrange).
      simpl. rewrite is_vowel_nat_ascii by exact Hc.
      rewrite Hv. reflexivity.
    + simpl. f_equal.
      rewrite IH by (apply char_range_tail in Hrange; exact Hrange).
      simpl. rewrite is_vowel_nat_ascii by exact Hc.
      rewrite Hv. reflexivity.
Qed.

Lemma problem_51_spec_remove_vowels_prefix_full : forall l,
  char_range l ->
  problem_51_spec l (remove_vowels_prefix (Zlength l) l).
Proof.
  intros. rewrite remove_vowels_prefix_full.
  apply problem_51_spec_remove_vowels_list. assumption.
Qed.

Lemma undef_full_to_seg_empty_undef_seg : forall x m,
  0 <= m ->
  CharArray.undef_full x m |-- CharArray.seg x 0 0 nil ** CharArray.undef_seg x 0 m.
Proof.
  intros x m Hm.
  unfold CharArray.undef_full, CharArray.seg, CharArray.undef_seg.
  unfold store_undef_array, store_array.
  replace (Z.to_nat (m - 0)) with (Z.to_nat m) by lia.
  simpl.
  entailer!.
Qed.

Lemma remove_vowels_prefix_step_len : forall i l len,
  0 <= i < len ->
  Zlength l = len ->
  remove_vowels_prefix (i + 1) l =
    if is_vowel (Znth i l 0)
    then remove_vowels_prefix i l
    else app (remove_vowels_prefix i l) (Znth i l 0 :: nil).
Proof.
  intros. rewrite remove_vowels_prefix_step by (rewrite H0; lia).
  reflexivity.
Qed.

Lemma is_vowel_false_iff : forall c,
  is_vowel c = false <->
    (c <> 65 /\ c <> 69 /\ c <> 73 /\ c <> 79 /\ c <> 85 /\
     c <> 97 /\ c <> 101 /\ c <> 105 /\ c <> 111 /\ c <> 117).
Proof.
  intros c. unfold is_vowel.
  repeat rewrite Bool.orb_false_iff.
  repeat rewrite Z.eqb_neq.
  tauto.
Qed.

Lemma remove_vowels_list_no_zero : forall l,
  (forall i, 0 <= i < Zlength l -> Znth i l 0 <> 0) ->
  forall k, 0 <= k < Zlength (remove_vowels_list l) -> Znth k (remove_vowels_list l) 0 <> 0.
Proof.
  induction l as [| c l IH]; simpl; intros Hl k Hk.
  - rewrite Zlength_nil in Hk. exfalso; lia.
  - assert (Hprem: forall i, 0 <= i < Zlength l -> Znth i l 0 <> 0).
    { intros i Hi.
      assert (Hi': 0 <= i + 1 < Zlength (c :: l)) by (rewrite Zlength_cons; lia).
      specialize (Hl (i + 1) Hi').
      rewrite Znth_cons in Hl by lia.
      replace (i + 1 - 1) with i in Hl by lia.
      exact Hl. }
    destruct (is_vowel c) eqn:Hv.
    + apply IH; [exact Hprem | assumption].
    + destruct (Z.eq_dec k 0).
      * subst. assert (H0: 0 <= 0 < Zlength (c :: l)) by (rewrite Zlength_cons; pose proof (Zlength_nonneg l); lia).
        specialize (Hl 0 H0). rewrite Znth0_cons in Hl. exact Hl.
      * assert (Hk': 0 <= k - 1 < Zlength (remove_vowels_list l)).
        { rewrite Zlength_cons in Hk. lia. }
        specialize (IH Hprem (k - 1) Hk').
        replace (Znth k (c :: remove_vowels_list l) 0) with (Znth (k - 1) (remove_vowels_list l) 0).
        -- exact IH.
        -- symmetry. apply Znth_cons. lia.
Qed.
