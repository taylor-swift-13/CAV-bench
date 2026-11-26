Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import compcert.lib.Integers.
Require Import SimpleC.SL.IntLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Import ListNotations.

Lemma row_len_z_74_eq_string_length_payload :
  forall row, row_len_z_74 row = string_length (row_payload_z_74 row).
Proof.
  intros. unfold row_len_z_74. reflexivity.
Qed.

Lemma row_len_z_74_nonneg :
  forall row, 0 <= row_len_z_74 row.
Proof.
  intros. rewrite row_len_z_74_eq_string_length_payload.
  apply string_length_nonneg.
Qed.

Lemma rows_total_len_z_74_nonneg :
  forall rows, 0 <= rows_total_len_z_74 rows.
Proof.
  induction rows; simpl.
  - lia.
  - apply Z.add_nonneg_nonneg; [apply row_len_z_74_nonneg | assumption].
Qed.

Lemma total_prefix_len_z_74_le_rows_total_len :
  forall rows k,
    0 <= k <= Zlength rows ->
    total_prefix_len_z_74 rows k <= rows_total_len_z_74 rows.
Proof.
  intros rows k Hk. unfold total_prefix_len_z_74.
  revert k Hk. induction rows as [|r rows IH]; intros.
  - rewrite Zlength_nil in Hk. assert (k = 0) by lia. subst. simpl. lia.
  - destruct (Z.eq_dec k 0).
    + subst. simpl. pose proof (row_len_z_74_nonneg r).
      pose proof (rows_total_len_z_74_nonneg rows). lia.
    + assert (0 < k <= Zlength (r :: rows)) by lia.
      replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by
        (rewrite Z2Nat.inj_sub by lia; simpl; lia).
      simpl.
      assert (0 <= k - 1 <= Zlength rows) by
        (rewrite Zlength_cons in Hk; lia).
      specialize (IH (k - 1) H0).
      lia.
Qed.

Lemma total_prefix_len_z_74_Zlength :
  forall rows,
    total_prefix_len_z_74 rows (Zlength rows) = rows_total_len_z_74 rows.
Proof.
  intros. unfold total_prefix_len_z_74.
  rewrite Zlength_correct. rewrite Nat2Z.id.
  apply f_equal. apply firstn_all.
Qed.

Lemma total_prefix_state_74_0 :
  forall rows, total_prefix_state_74 rows 0 0.
Proof.
  intros. unfold total_prefix_state_74, total_prefix_len_z_74.
  split; [split; [lia | apply Zlength_nonneg] | reflexivity].
Qed.

Lemma total_prefix_state_74_Zlength :
  forall rows num,
    total_prefix_state_74 rows (Zlength rows) num ->
    num = rows_total_len_z_74 rows.
Proof.
  intros rows num H. unfold total_prefix_state_74 in H.
  destruct H as [_ H]. rewrite total_prefix_len_z_74_Zlength in H. auto.
Qed.

Lemma rows_total_len_z_74_singleton :
  forall row,
    rows_total_len_z_74 (row :: nil) = row_len_z_74 row.
Proof.
  intros. simpl. lia.
Qed.

Lemma rows_total_len_z_74_app :
  forall rows1 rows2,
    rows_total_len_z_74 (rows1 ++ rows2) =
    rows_total_len_z_74 rows1 + rows_total_len_z_74 rows2.
Proof.
  induction rows1; intros; simpl.
  - lia.
  - rewrite IHrows1. lia.
Qed.

Lemma firstn_Z_S :
  forall (rows : list (list Z)) i,
    0 <= i < Zlength rows ->
    firstn (S (Z.to_nat i)) rows = firstn (Z.to_nat i) rows ++ Znth i rows nil :: nil.
Proof.
  intros rows i Hi. revert i Hi.
  induction rows as [|r rows IH]; intros.
  - exfalso. rewrite Zlength_nil in Hi. lia.
  - destruct (Z.eq_dec i 0).
    + subst. simpl. reflexivity.
    + assert (0 <= i - 1 < Zlength rows) by (rewrite Zlength_cons in Hi; lia).
      replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by
        (rewrite Z2Nat.inj_sub by lia; simpl; lia).
      replace (Znth i (r::rows) nil) with (Znth (i - 1) rows nil) by
        (rewrite Znth_cons by lia; reflexivity).
      rewrite !firstn_cons. simpl. f_equal; auto. apply IH. lia.
Qed.

Lemma total_prefix_state_74_step :
  forall rows i num1 retval,
    0 <= i < Zlength rows ->
    total_prefix_state_74 rows i num1 ->
    retval = row_len_z_74 (Znth i rows nil) ->
    total_prefix_state_74 rows (i + 1) (num1 + retval).
Proof.
  intros rows i num1 retval Hi Hstate Hrow.
  unfold total_prefix_state_74 in *.
  destruct Hstate as [Hir Hnum].
  split.
  - rewrite Zlength_correct in *. lia.
  - unfold total_prefix_len_z_74 in *.
    rewrite Hnum, Hrow.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by
      (rewrite Z2Nat.inj_add by lia; simpl; lia).
    rewrite firstn_Z_S by lia.
    rewrite rows_total_len_z_74_app.
    rewrite rows_total_len_z_74_singleton. lia.
Qed.

Lemma rows_well_formed_74_row_props :
  forall rows n k,
    rows_well_formed_74 rows n ->
    0 <= k < n ->
    Znth k rows nil = c_string (row_payload_z_74 (Znth k rows nil)) /\
    valid_string (row_payload_z_74 (Znth k rows nil)) /\
    string_length (row_payload_z_74 (Znth k rows nil)) < INT_MAX.
Proof.
  intros rows n k Hwf Hk.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrows]]].
  specialize (Hrows k Hk).
  destruct Hrows as [Heq [Hvalid Hlen]].
  split; [auto | split; [apply Hvalid | apply Hlen] ].
Qed.

Lemma rows_well_formed_74_total_bound :
  forall rows n,
    rows_well_formed_74 rows n ->
    0 <= rows_total_len_z_74 rows <= INT_MAX.
Proof.
  intros rows n Hwf. unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ Hrest]. destruct Hrest as [_ Hrest]. destruct Hrest as [Htot _].
  destruct Htot as [Hlow Hhigh]; split; auto.
Qed.

Lemma c_string_Zlength_payload :
  forall payload,
    Zlength (c_string payload) = string_length payload + 1.
Proof.
  intros. unfold c_string, string_length. rewrite Zlength_app. rewrite Zlength_cons, Zlength_nil. lia.
Qed.

Lemma store_string_char_array_eq :
  forall p s,
    store_string p s = CharArray.full p (string_length s + 1) (c_string s).
Proof.
  intros. unfold store_string. reflexivity.
Qed.

Lemma total_prefix_state_74_next_le_total :
  forall rows n i num1 retval,
    rows_well_formed_74 rows n ->
    0 <= i < n ->
    total_prefix_state_74 rows i num1 ->
    retval = row_len_z_74 (Znth i rows nil) ->
    num1 + retval <= rows_total_len_z_74 rows.
Proof.
  intros rows n i num1 retval Hwf Hi Hstate Hrow.
  assert (HZ: Zlength rows = n) by (unfold rows_well_formed_74 in Hwf; destruct Hwf as [HZ _]; auto).
  assert (0 <= i < Zlength rows) by lia.
  pose proof (total_prefix_state_74_step rows i num1 retval H Hstate Hrow) as Hstep.
  unfold total_prefix_state_74 in Hstep.
  destruct Hstep as [_ Hnum].
  rewrite Hnum.
  apply total_prefix_len_z_74_le_rows_total_len. lia.
Qed.

Lemma total_prefix_state_74_next_le_INT_MAX :
  forall rows n i num1 retval,
    rows_well_formed_74 rows n ->
    0 <= i < n ->
    total_prefix_state_74 rows i num1 ->
    retval = row_len_z_74 (Znth i rows nil) ->
    num1 + retval <= INT_MAX.
Proof.
  intros rows n i num1 retval Hwf Hi Hstate Hrow.
  apply Z.le_trans with (m := rows_total_len_z_74 rows).
  - apply (total_prefix_state_74_next_le_total rows n i); auto.
  - apply rows_well_formed_74_total_bound in Hwf. lia.
Qed.

Lemma rows_total_len_z_74_bound_by_INT_MAX :
  forall rows n,
    rows_well_formed_74 rows n ->
    rows_total_len_z_74 rows <= INT_MAX.
Proof.
  intros. apply rows_well_formed_74_total_bound in H. lia.
Qed.

Lemma string_length_string_of_list_z_74 :
  forall payload,
    Z.of_nat (String.length (string_of_list_z_74 payload)) = string_length payload.
Proof.
  induction payload as [|z payload IH]; intros.
  - simpl. unfold string_length. rewrite Zlength_nil. reflexivity.
  - simpl. rewrite Zpos_P_of_succ_nat. rewrite IH.
    unfold string_length. rewrite Zlength_cons. lia.
Qed.

Lemma row_string_z_74_length :
  forall row,
    Z.of_nat (String.length (row_string_z_74 row)) = row_len_z_74 row.
Proof.
  intros. unfold row_string_z_74, row_len_z_74.
  rewrite string_length_string_of_list_z_74. reflexivity.
Qed.

Lemma fold_left_string_length_accum :
  forall rows acc,
    fold_left (fun acc0 s => (acc0 + String.length s)%nat)
              (map row_string_z_74 rows) acc =
    (acc + fold_left (fun acc0 s => (acc0 + String.length s)%nat)
                     (map row_string_z_74 rows) 0)%nat.
Proof.
  induction rows as [|r rows IH]; intros acc.
  - simpl. lia.
  - simpl.
    rewrite (IH (acc + String.length (row_string_z_74 r))%nat).
    rewrite (IH (String.length (row_string_z_74 r))).
    lia.
Qed.

Lemma rows_total_len_z_74_eq_spec_sum :
  forall rows,
    Z.of_nat (fold_left (fun acc s => (acc + String.length s)%nat)
                        (map row_string_z_74 rows) 0%nat) =
    rows_total_len_z_74 rows.
Proof.
  induction rows as [|r rows IH]; intros.
  - simpl. reflexivity.
  - simpl. rewrite fold_left_string_length_accum.
    rewrite Nat2Z.inj_add. rewrite row_string_z_74_length.
    rewrite IH. reflexivity.
Qed.

Lemma problem_74_spec_z_select_left :
  forall rows1 rows2,
    rows_total_len_z_74 rows1 <= rows_total_len_z_74 rows2 ->
    problem_74_spec_z rows1 rows2 rows1.
Proof.
  intros rows1 rows2 Hle.
  unfold problem_74_spec_z, problem_74_spec, rows_to_strings_z_74.
  left. split; auto.
  rewrite <- (rows_total_len_z_74_eq_spec_sum rows1) in Hle.
  rewrite <- (rows_total_len_z_74_eq_spec_sum rows2) in Hle.
  apply Nat2Z.inj_le. exact Hle.
Qed.

Lemma problem_74_spec_z_select_right :
  forall rows1 rows2,
    rows_total_len_z_74 rows1 > rows_total_len_z_74 rows2 ->
    problem_74_spec_z rows1 rows2 rows2.
Proof.
  intros rows1 rows2 Hgt.
  unfold problem_74_spec_z, problem_74_spec, rows_to_strings_z_74.
  right. split; auto.
  rewrite <- (rows_total_len_z_74_eq_spec_sum rows1) in Hgt.
  rewrite <- (rows_total_len_z_74_eq_spec_sum rows2) in Hgt.
  apply Nat2Z.inj_lt. lia.
Qed.
