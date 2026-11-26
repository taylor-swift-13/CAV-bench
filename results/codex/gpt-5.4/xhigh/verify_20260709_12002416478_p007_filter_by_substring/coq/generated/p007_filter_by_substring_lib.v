Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
Require Import SimpleC.StdLib.string_lib.
Require Import p007_filter_by_substring.

Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.

Lemma ascii_of_z_7_inj :
  forall x y,
    0 <= x <= 127 ->
    0 <= y <= 127 ->
    ascii_of_z_7 x = ascii_of_z_7 y ->
    x = y.
Proof.
  intros x y Hx Hy Heq.
  unfold ascii_of_z_7 in Heq.
  apply (f_equal nat_of_ascii) in Heq.
  rewrite !nat_ascii_embedding in Heq; lia.
Qed.

Lemma valid_string_cons_tail :
  forall x xs,
    valid_string (x :: xs) ->
    valid_string xs.
Proof.
  intros x xs [Hall Hno].
  split.
  - intros i Hi.
    specialize (Hall (i + 1)).
    replace (Znth i xs 0) with (Znth (i + 1) (x :: xs) 0).
    2:{ rewrite Znth_cons by lia. f_equal. lia. }
    apply Hall. rewrite Zlength_cons. lia.
  - intros i Hi.
    specialize (Hno (i + 1)).
    replace (Znth i xs 0) with (Znth (i + 1) (x :: xs) 0).
    2:{ rewrite Znth_cons by lia. f_equal. lia. }
    apply Hno. rewrite Zlength_cons. lia.
Qed.

Lemma valid_string_head_range :
  forall x xs,
    valid_string (x :: xs) ->
    0 <= x <= 127.
Proof.
  intros x xs [Hall _].
  assert (0 <= 0 < Zlength (x :: xs)) as Hidx.
  { rewrite Zlength_cons. pose proof (Zlength_nonneg xs). lia. }
  pose proof (Hall 0 Hidx) as Hx.
  exact Hx.
Qed.

Lemma string_prefix_true_implies_substring_at_0 :
  forall s sub,
    valid_string s ->
    valid_string sub ->
    String.prefix (string_of_list_z_7 sub) (string_of_list_z_7 s) = true ->
    substring_at s sub 0.
Proof.
  intros s sub Hs Hsub.
  revert s Hs.
  induction sub as [| a sub IH]; intros s Hs Hprefix.
  - unfold substring_at.
    simpl.
    split.
    + pose proof (string_length_nonneg s). lia.
    + split.
      * apply string_length_nonneg.
      * intros k Hk.
        unfold string_length in Hk.
        rewrite Zlength_nil in Hk.
        lia.
  - destruct s as [| b s']; simpl in Hprefix.
    + discriminate.
    + destruct (ascii_dec (ascii_of_z_7 a) (ascii_of_z_7 b)) as [Heq | Hneq].
      2: discriminate.
      assert (Ha : 0 <= a <= 127) by (apply valid_string_head_range with (xs := sub); exact Hsub).
      assert (Hb : 0 <= b <= 127) by (apply valid_string_head_range with (xs := s'); exact Hs).
      assert (Hab : a = b) by (apply ascii_of_z_7_inj; assumption).
      subst b.
      assert (Htail : substring_at s' sub 0).
      {
        apply IH.
        - apply valid_string_cons_tail in Hsub; exact Hsub.
        - apply valid_string_cons_tail in Hs; exact Hs.
        - exact Hprefix.
      }
      destruct Htail as [Hi0 [Hlen Hmatch]].
      unfold substring_at.
      repeat split.
      * lia.
      * pose proof (string_length_nonneg (a :: s')).
        lia.
      * unfold string_length in *.
        rewrite !Zlength_cons in *.
        lia.
      * intros k Hk.
        destruct (Z.eq_dec k 0).
        -- subst k. reflexivity.
        -- rewrite Znth_cons by lia.
           rewrite Znth_cons by lia.
           specialize (Hmatch (k - 1)).
           replace (0 + (k - 1)) with (k - 1) in Hmatch by lia.
           assert (0 <= k - 1 < string_length sub) as Hk'.
           {
             unfold string_length in *.
             rewrite Zlength_cons in Hk.
             lia.
           }
           apply Hmatch; exact Hk'.
Qed.

Lemma substring_at_tail :
  forall a s sub i,
    substring_at s sub i ->
    substring_at (a :: s) sub (i + 1).
Proof.
  intros a s sub i [Hi0 [Hlen Hmatch]].
  unfold substring_at.
  repeat split.
  - lia.
  - unfold string_length in *.
    rewrite Zlength_cons.
    lia.
  - unfold string_length in *.
    rewrite Zlength_cons.
    lia.
  - intros k Hk.
    rewrite Znth_cons by lia.
    replace (i + 1 + k - 1) with (i + k) by lia.
    apply Hmatch; lia.
Qed.

Lemma substring_at_uncons :
  forall a s sub i,
    0 < i ->
    substring_at (a :: s) sub i ->
    substring_at s sub (i - 1).
Proof.
  intros a s sub i Hi [Hi0 [Hlen Hmatch]].
  unfold substring_at.
  repeat split.
  - lia.
  - unfold string_length in *.
    rewrite Zlength_cons in Hi0.
    lia.
  - unfold string_length in *.
    rewrite Zlength_cons in Hlen.
    lia.
  - intros k Hk.
    specialize (Hmatch k).
    rewrite Znth_cons in Hmatch by lia.
    replace (i + k - 1) with ((i - 1) + k) in Hmatch by lia.
    apply Hmatch; lia.
Qed.

Lemma substring_at_0_implies_string_prefix_true :
  forall s sub,
    valid_string s ->
    valid_string sub ->
    substring_at s sub 0 ->
    String.prefix (string_of_list_z_7 sub) (string_of_list_z_7 s) = true.
Proof.
  intros s sub Hs Hsub.
  revert s Hs.
  induction sub as [| a sub IH]; intros s Hs Hsubat.
  - destruct (string_of_list_z_7 s); reflexivity.
  - destruct s as [| b s'].
    + destruct Hsubat as [_ [Hlen _]].
      unfold string_length in Hlen.
      rewrite Zlength_nil in Hlen.
      rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg sub).
      lia.
    + destruct Hsubat as [Hi0 [Hlen Hmatch]].
      assert (Hab : a = b).
      {
        assert (Hz : Znth 0 (b :: s') 0 = Znth 0 (a :: sub) 0).
        {
          apply Hmatch.
          unfold string_length.
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg sub).
          lia.
        }
        change (Znth 0 (b :: s') 0) with b in Hz.
        change (Znth 0 (a :: sub) 0) with a in Hz.
        symmetry.
        exact Hz.
      }
      subst b.
      assert (Htail : substring_at s' sub 0).
      {
        unfold substring_at.
        repeat split.
        - pose proof (string_length_nonneg s'). lia.
        - apply string_length_nonneg.
        - unfold string_length in *.
          rewrite !Zlength_cons in Hlen.
          lia.
        - intros k Hk.
          specialize (Hmatch (k + 1)).
          assert (0 <= k + 1 < string_length (a :: sub)) as Hk'.
          {
            unfold string_length in *.
            rewrite Zlength_cons.
            lia.
          }
          specialize (Hmatch Hk').
          rewrite Znth_cons in Hmatch by lia.
          rewrite Znth_cons in Hmatch by lia.
          replace (0 + (k + 1) - 1) with k in Hmatch by lia.
          replace (k + 1 - 1) with k in Hmatch by lia.
          exact Hmatch.
      }
      simpl.
      destruct (ascii_dec (ascii_of_z_7 a) (ascii_of_z_7 a)) as [_|Hcontra].
      2: contradiction.
      apply IH.
      * apply valid_string_cons_tail in Hsub; exact Hsub.
      * apply valid_string_cons_tail in Hs; exact Hs.
      * exact Htail.
Qed.

Lemma contains_substring_true_exists_substring_at :
  forall s sub,
    valid_string s ->
    valid_string sub ->
    contains_substring (string_of_list_z_7 s) (string_of_list_z_7 sub) = true ->
    exists i, substring_at s sub i.
Proof.
  intros s sub Hs Hsub.
  revert sub Hsub.
  induction s as [| a s' IH]; intros sub Hsub Hcontains.
  - destruct sub as [| b sub'].
    + exists 0.
      unfold substring_at.
      simpl.
      split.
      { unfold string_length.
        rewrite Zlength_nil.
        lia. }
      split.
      { unfold string_length.
        rewrite Zlength_nil.
        lia. }
      { intros k Hk.
        unfold string_length in Hk.
        rewrite Zlength_nil in Hk.
        lia. }
    + simpl in Hcontains. discriminate.
  - simpl in Hcontains.
    destruct (String.prefix (string_of_list_z_7 sub)
      (String (ascii_of_z_7 a) (string_of_list_z_7 s'))) eqn:Hprefix.
    + exists 0.
      apply string_prefix_true_implies_substring_at_0.
      * exact Hs.
      * exact Hsub.
      * exact Hprefix.
    + simpl in Hprefix.
      rewrite Hprefix in Hcontains.
      apply IH in Hcontains.
      * destruct Hcontains as [i Hi].
        exists (i + 1).
        apply substring_at_tail; exact Hi.
      * apply valid_string_cons_tail in Hs; exact Hs.
      * exact Hsub.
Qed.

Lemma substring_at_implies_contains_substring_true :
  forall s sub i,
    valid_string s ->
    valid_string sub ->
    substring_at s sub i ->
    contains_substring (string_of_list_z_7 s) (string_of_list_z_7 sub) = true.
Proof.
  intros s sub i Hs Hsub.
  revert i Hs.
  induction s as [| a s' IH]; intros i Hs Hsubat.
  - destruct Hsubat as [Hi0 [Hlen _]].
    unfold string_length in Hlen.
    rewrite Zlength_nil in Hlen.
    destruct sub as [| b sub'].
    + reflexivity.
    + rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg sub').
      lia.
  - simpl.
    destruct (Z.eq_dec i 0).
    + subst i.
      pose proof (substring_at_0_implies_string_prefix_true
        (a :: s') sub Hs Hsub Hsubat) as Hprefix.
      simpl in Hprefix.
      rewrite Hprefix.
      reflexivity.
    + destruct (String.prefix (string_of_list_z_7 sub)
        (String (ascii_of_z_7 a) (string_of_list_z_7 s'))) eqn:Hprefix.
      * simpl in Hprefix.
        rewrite Hprefix.
        reflexivity.
      * simpl in Hprefix.
        rewrite Hprefix.
        apply (IH (i - 1)).
        -- apply valid_string_cons_tail in Hs; exact Hs.
        -- assert (0 < i) as Hi_pos.
           { destruct Hsubat as [Hi0 _]. lia. }
           apply substring_at_uncons with (a := a); assumption.
Qed.

Lemma strstr_result_nonzero_contains_substring_true :
  forall row sub ret p,
    valid_string row ->
    valid_string sub ->
    strstr_result row sub ret p ->
    ret <> 0 ->
    contains_substring (string_of_list_z_7 row) (string_of_list_z_7 sub) = true.
Proof.
  intros row sub ret p Hrow Hsub Hres Hnz.
  unfold strstr_result in Hres.
  destruct Hres as [[i [Hat [_ [Hret Hretnz]]]] | [Hnone Hret]].
  - subst ret.
    apply (substring_at_implies_contains_substring_true row sub i); assumption.
  - subst ret. contradiction.
Qed.

Lemma strstr_result_zero_contains_substring_false :
  forall row sub ret p,
    valid_string row ->
    valid_string sub ->
    strstr_result row sub ret p ->
    ret = 0 ->
    contains_substring (string_of_list_z_7 row) (string_of_list_z_7 sub) = false.
Proof.
  intros row sub ret p Hrow Hsub Hres Hz.
  unfold strstr_result in Hres.
  destruct Hres as [[i [Hat [_ [Hret Hretnz]]]] | [Hnone Hret]].
  - subst ret. contradiction.
  - subst ret.
    destruct (contains_substring (string_of_list_z_7 row) (string_of_list_z_7 sub)) eqn:Hc; auto.
    exfalso.
    apply contains_substring_true_exists_substring_at in Hc; auto.
    destruct Hc as [i Hi].
    pose proof Hi as Hi_at.
    destruct Hi as [Hi0 _].
    apply (Hnone i Hi0).
    exact Hi_at.
Qed.

Lemma filter_substring_rows_7_snoc_hit :
  forall prefix row sub,
    contains_substring (row_string_z_7 row) (string_of_list_z_7 sub) = true ->
    filter_substring_rows_7 (prefix ++ row :: nil) sub =
      filter_substring_rows_7 prefix sub ++ row :: nil.
Proof.
  induction prefix as [| x prefix IH]; intros row sub Hhit; simpl.
  - rewrite Hhit. reflexivity.
  - destruct (contains_substring (row_string_z_7 x) (string_of_list_z_7 sub)); simpl.
    + rewrite (IH row sub Hhit). reflexivity.
    + rewrite (IH row sub Hhit). reflexivity.
Qed.

Lemma filter_substring_rows_7_snoc_miss :
  forall prefix row sub,
    contains_substring (row_string_z_7 row) (string_of_list_z_7 sub) = false ->
    filter_substring_rows_7 (prefix ++ row :: nil) sub =
      filter_substring_rows_7 prefix sub.
Proof.
  induction prefix as [| x prefix IH]; intros row sub Hhit; simpl.
  - rewrite Hhit. reflexivity.
  - destruct (contains_substring (row_string_z_7 x) (string_of_list_z_7 sub)); simpl.
    + rewrite (IH row sub Hhit). reflexivity.
    + rewrite (IH row sub Hhit). reflexivity.
Qed.

Lemma firstn_succ_Znth :
  forall {A} (d : A) rows i,
    0 <= i < Zlength rows ->
    firstn (Z.to_nat (i + 1)) rows =
      firstn (Z.to_nat i) rows ++ nth (Z.to_nat i) rows d :: nil.
Proof.
  intros A d rows i Hi.
  rewrite Zlength_correct in Hi.
  assert (Hi_nat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite Hi_nat.
  rewrite (firstn_skipSn d (Z.to_nat i) rows) at 1 by lia.
  rewrite firstn_app.
  rewrite firstn_all2.
  2:{
    rewrite firstn_length.
    rewrite Nat.min_l by lia.
    lia.
  }
  rewrite firstn_length.
  rewrite Nat.min_l by lia.
  replace ((S (Z.to_nat i) - Z.to_nat i)%nat) with 1%nat by lia.
  simpl.
  reflexivity.
Qed.

Lemma filter_substring_state_7_init :
  forall rows sub,
    filter_substring_state_7 rows sub 0 nil.
Proof.
  intros rows sub.
  unfold filter_substring_state_7, filter_substring_prefix_7.
  simpl.
  split.
  - rewrite Zlength_correct. lia.
  - reflexivity.
Qed.

Lemma filter_substring_state_7_step_hit :
  forall rows sub i output_rows,
    filter_substring_state_7 rows sub i output_rows ->
    0 <= i < Zlength rows ->
    contains_substring (row_string_z_7 (Znth i rows nil)) (string_of_list_z_7 sub) = true ->
    filter_substring_state_7 rows sub (i + 1) (output_rows ++ Znth i rows nil :: nil).
Proof.
  intros rows sub i output_rows [Hrange Hout] Hi Hhit.
  unfold filter_substring_state_7, filter_substring_prefix_7 in *.
  split.
  - lia.
  - subst output_rows.
    rewrite (firstn_succ_Znth (@nil Z) rows i) by exact Hi.
    symmetry.
    apply filter_substring_rows_7_snoc_hit.
    exact Hhit.
Qed.

Lemma filter_substring_state_7_step_miss :
  forall rows sub i output_rows,
    filter_substring_state_7 rows sub i output_rows ->
    0 <= i < Zlength rows ->
    contains_substring (row_string_z_7 (Znth i rows nil)) (string_of_list_z_7 sub) = false ->
    filter_substring_state_7 rows sub (i + 1) output_rows.
Proof.
  intros rows sub i output_rows [Hrange Hout] Hi Hhit.
  unfold filter_substring_state_7, filter_substring_prefix_7 in *.
  split.
  - lia.
  - subst output_rows.
    rewrite (firstn_succ_Znth (@nil Z) rows i) by exact Hi.
    symmetry.
    apply filter_substring_rows_7_snoc_miss.
    exact Hhit.
Qed.

Lemma rows_to_strings_z_7_filter_substring_rows_7 :
  forall rows sub,
    rows_to_strings_z_7 (filter_substring_rows_7 rows sub) =
      filter_by_substring_impl (rows_to_strings_z_7 rows) (string_of_list_z_7 sub).
Proof.
  induction rows as [| row rows IH]; intros sub; simpl.
  - reflexivity.
  - destruct (contains_substring (row_string_z_7 row) (string_of_list_z_7 sub)); simpl;
      rewrite IH; reflexivity.
Qed.

Lemma filter_substring_state_7_complete :
  forall rows sub output_rows,
    filter_substring_state_7 rows sub (Zlength rows) output_rows ->
    problem_7_spec_z rows sub output_rows.
Proof.
  intros rows sub output_rows [Hrange Hout].
  unfold filter_substring_state_7, filter_substring_prefix_7 in Hout.
  unfold problem_7_spec_z, problem_7_spec.
  subst output_rows.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  rewrite firstn_all.
  apply rows_to_strings_z_7_filter_substring_rows_7.
Qed.
