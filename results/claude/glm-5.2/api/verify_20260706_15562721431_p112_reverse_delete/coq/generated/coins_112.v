Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.Bool.Bool.
Require Import AUXLib.ListLib.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.
Local Open Scope Z_scope.

(* Character membership *)
Definition char_in_z_112 (ch : Z) (c_l : list Z) : Prop :=
  In ch c_l.

Lemma list_eqb_Z_refl : forall (l : list Z), list_eqb Z.eqb l l = true.
Proof.
  induction l; simpl.
  - reflexivity.
  - rewrite Z.eqb_refl, IHl. reflexivity.
Qed.

Lemma list_eqb_Z_eq : forall (l1 l2 : list Z),
  list_eqb Z.eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| h1 t1 IH]; intros l2; destruct l2 as [| h2 t2]; simpl.
  - split; intros; reflexivity.
  - split; intros H; discriminate H.
  - split; intros H; discriminate H.
  - split.
    + intros H. apply andb_prop in H. destruct H as [Hb Ht].
      assert (h1 = h2) by (apply Z.eqb_eq; exact Hb). subst h2.
      assert (t1 = t2) by (apply IH; exact Ht). subst t2. reflexivity.
    + intros Heq. inversion Heq. subst. apply andb_true_intro. split.
      * apply Z.eqb_refl.
      * apply IH. reflexivity.
Qed.

(* Boolean rows as C strings: "True\0" and "False\0" *)
Definition bool_row_112 (b : bool) : list Z :=
  if b then [84; 114; 117; 101; 0]
  else [70; 97; 108; 115; 101; 0].

(* Palindrome check *)
Definition pal_bool_112 (l : list Z) : bool :=
  if list_eqb Z.eqb l (rev l) then true else false.

(* Filter: delete all characters in c_l from s_l *)
Fixpoint delete_chars_z (s_l c_l : list Z) : list Z :=
  match s_l with
  | [] => []
  | h :: t => if existsb (fun x => Z.eqb x h) c_l
              then delete_chars_z t c_l
              else h :: delete_chars_z t c_l
  end.

(* Output rows: [filtered_string, bool_string] *)
Definition reverse_delete_rows_112 (s_l c_l : list Z) : list (list Z) :=
  let filtered := delete_chars_z s_l c_l in
  (filtered :: bool_row_112(pal_bool_112(filtered)) :: nil).

(* Precondition *)
Definition problem_112_pre_z (s_l c_l : list Z) : Prop := True.

Definition valid_reverse_delete_input_112 (s_l c_l : list Z) : Prop := True.

(* Spec *)
Definition problem_112_spec_z (s_l c_l : list Z) (output_rows : list (list Z)) : Prop :=
  output_rows = reverse_delete_rows_112 s_l c_l.

(* Filter prefix state: after processing first i chars of s_l *)
Definition filter_prefix_state_112 (s_l c_l : list Z) (i : Z) (filtered_l : list Z) : Prop :=
  filtered_l = delete_chars_z (sublist 0 i s_l) c_l.

(* Palindrome scan state: after scanning i pairs from both ends *)
Definition palindrome_scan_state_112 (filtered_l : list Z) (i : Z) (pal : Z) : Prop :=
  (pal = 1 /\ forall j, 0 <= j -> j < i ->
    Znth j filtered_l 0 = Znth (Zlength filtered_l - 1 - j) filtered_l 0)
  \/
  (pal = 0 /\ exists j, 0 <= j /\ j < i /\
    Znth j filtered_l 0 <> Znth (Zlength filtered_l - 1 - j) filtered_l 0).

(* Helper lemmas *)

Lemma Zlength_nonneg_112 : forall {A} (l : list A), 0 <= Zlength l.
Proof. intros A l. unfold Zlength. rewrite Zlength_correct. lia. Qed.

Lemma Zlength_nil_112 : Zlength (@nil Z) = 0.
Proof. reflexivity. Qed.

Lemma delete_chars_z_nil : forall c_l, delete_chars_z [] c_l = [].
Proof. intros. reflexivity. Qed.

Lemma delete_chars_z_length : forall s_l c_l,
  (length (delete_chars_z s_l c_l) <= length s_l)%nat.
Proof.
  intros s_l c_l.
  induction s_l as [| h t IH]; simpl.
  - reflexivity.
  - destruct (existsb (fun x => Z.eqb x h) c_l) eqn:E.
    + lia.
    + simpl. lia.
Qed.

Lemma delete_chars_z_length_le : forall s_l c_l,
  Zlength (delete_chars_z s_l c_l) <= Zlength s_l.
Proof.
  intros s_l c_l.
  rewrite !Zlength_correct.
  apply Nat2Z.inj_le.
  apply delete_chars_z_length.
Qed.

Lemma sublist_0_zlength : forall {A} (l : list A),
  sublist 0 (Zlength l) l = l.
Proof.
  intros A l.
  unfold sublist.
  replace (Z.to_nat 0) with 0%nat by reflexivity.
  simpl.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  apply firstn_all.
Qed.

Lemma filter_prefix_state_init : forall s_l c_l,
  filter_prefix_state_112 s_l c_l 0 [].
Proof.
  intros. unfold filter_prefix_state_112.
  unfold sublist. replace (Z.to_nat 0) with 0%nat by reflexivity.
  simpl. reflexivity.
Qed.

Lemma filter_prefix_state_full : forall s_l c_l n,
  n = string_length s_l ->
  filter_prefix_state_112 s_l c_l n (delete_chars_z s_l c_l).
Proof.
  intros s_l c_l n Hn.
  unfold filter_prefix_state_112.
  unfold string_length in Hn.
  rewrite Hn.
  rewrite sublist_0_zlength.
  reflexivity.
Qed.

Lemma palindrome_scan_state_init : forall filtered_l,
  palindrome_scan_state_112 filtered_l 0 1.
Proof.
  intros. unfold palindrome_scan_state_112.
  left. split. reflexivity.
  intros j Hj0 Hj. lia.
Qed.

Lemma Zlength_delete_chars_z_nonneg : forall s_l c_l,
  0 <= Zlength (delete_chars_z s_l c_l).
Proof. intros. apply Zlength_nonneg_112. Qed.

(* Palindrome scan state step lemmas *)

Lemma palindrome_scan_state_step_match : forall l i,
  palindrome_scan_state_112 l i 1 ->
  0 <= i ->
  i < Zlength l ->
  Znth i l 0 = Znth (Zlength l - 1 - i) l 0 ->
  palindrome_scan_state_112 l (i + 1) 1.
Proof.
  intros l i Hstate Hi0 Hilength Hmatch.
  unfold palindrome_scan_state_112 in *.
  destruct Hstate as [[Hpal Hall] | [Hpal [j [Hj0 [Hji Hneq]]]]].
  - left. split. reflexivity.
    intros j' Hj'0 Hj'i.
    assert (j' <= i) by lia.
    destruct (Z_lt_ge_dec j' i) as [Hj'i' | Hj'eq].
    + apply (Hall j' Hj'0 Hj'i').
    + assert (j' = i) by lia. subst j'.
      exact Hmatch.
  - exfalso. lia.
Qed.

Lemma palindrome_scan_state_step_keep_zero : forall l i m,
  palindrome_scan_state_112 l i 0 ->
  i <= m ->
  palindrome_scan_state_112 l m 0.
Proof.
  intros l i m Hstate Him.
  unfold palindrome_scan_state_112 in *.
  destruct Hstate as [[Hpal _] | [Hpal [j [Hj0 [Hji Hneq]]]]].
  - exfalso. lia.
  - right. split. reflexivity.
    exists j. split. exact Hj0. split. lia. exact Hneq.
Qed.

Lemma palindrome_scan_state_mismatch_to_zero : forall l i m,
  0 <= i ->
  i < m ->
  Znth i l 0 <> Znth (Zlength l - 1 - i) l 0 ->
  palindrome_scan_state_112 l m 0.
Proof.
  intros l i m Hi0 Him Hneq.
  unfold palindrome_scan_state_112.
  right. split. reflexivity.
  exists i. split. exact Hi0. split. exact Him. exact Hneq.
Qed.

Lemma palindrome_scan_state_final_one : forall l m,
  palindrome_scan_state_112 l m 1 ->
  m >= Zlength l / 2 ->
  m <= Zlength l ->
  pal_bool_112 l = true.
Proof.
  intros l m Hstate Hm Hmle.
  unfold pal_bool_112.
  unfold palindrome_scan_state_112 in Hstate.
  destruct Hstate as [[_ Hall] | [Hpal [j [Hj0 [Hji Hneq]]]]].
  - (* All pairs match up to m >= Zlength l / 2 *)
    (* Need to show list_eqb Z.eqb l (rev l) = true *)
    (* This means l = rev l elementwise *)
    assert (Hforall : forall j, 0 <= j -> j < Zlength l ->
      Znth j l 0 = Znth (Zlength l - 1 - j) l 0).
    { intros j Hj0 Hjl.
      destruct (Z_lt_ge_dec j m) as [Hjm | Hjm].
      + apply (Hall j Hj0 Hjm).
      + (* j >= m >= Zlength l / 2 *)
        (* mirror index = Zlength l - 1 - j *)
        (* If mirror < m, use Hall; if mirror >= m, then j = mirror (middle element) *)
        destruct (Z_lt_ge_dec (Zlength l - 1 - j) m) as [Hmir | Hmir].
        * assert (Hmir_val : Znth (Zlength l - 1 - j) l 0 = Znth (Zlength l - 1 - (Zlength l - 1 - j)) l 0).
          { apply Hall. lia. exact Hmir. }
          replace (Zlength l - 1 - (Zlength l - 1 - j)) with j in Hmir_val by lia.
          symmetry. exact Hmir_val.
        * (* mirror >= m, so both j and mirror >= m >= Zlength l / 2 *)
          (* This means j = Zlength l - 1 - j (middle element for odd length) *)
          assert (Hdiv : 2 * (Zlength l / 2) <= Zlength l) by (apply Z.mul_div_le; lia).
          assert (Hdiv2 : Zlength l < 2 * (Zlength l / 2 + 1)) by (apply Z.mul_succ_div_gt; lia).
          assert (Heq : j = Zlength l - 1 - j) by nia.
          rewrite <- Heq. reflexivity. }
    (* Prove l = rev l using nth_ext *)
    assert (Hnth : forall n, (n < length l)%nat -> nth n l 0 = nth n (rev l) 0).
    { intros n Hn.
      rewrite rev_nth by exact Hn.
      assert (Hj0 : 0 <= Z.of_nat n) by lia.
      assert (Hjl : Z.of_nat n < Zlength l) by (rewrite Zlength_correct; lia).
      specialize (Hforall (Z.of_nat n) Hj0 Hjl).
      unfold Znth in Hforall.
      rewrite Nat2Z.id in Hforall.
      rewrite Zlength_correct in Hforall.
      replace (Z.of_nat (length l) - 1 - Z.of_nat n) with (Z.of_nat (length l - S n)) in Hforall.
      2: { rewrite Nat2Z.inj_sub. 2: lia. lia. }
      rewrite Nat2Z.id in Hforall.
      exact Hforall. }
    assert (Hlen : (length l = length (rev l))%nat) by (rewrite length_rev; reflexivity).
    assert (Hrev : l = rev l) by (exact (@nth_ext Z l (rev l) 0 0 Hlen Hnth)).
    rewrite Hrev, rev_involutive, <- Hrev.
    rewrite list_eqb_Z_refl. reflexivity.
  - (* There's a mismatch, but pal=1 is impossible since m >= Zlength l / 2 *)
    (* Actually this case shouldn't happen since Hpal = 0 but we're proving pal=1 *)
    lia.
Qed.

Lemma palindrome_scan_state_final_zero : forall l m,
  palindrome_scan_state_112 l m 0 ->
  m >= Zlength l / 2 ->
  m <= Zlength l ->
  pal_bool_112 l = false.
Proof.
  intros l m Hstate Hm Hmle.
  unfold pal_bool_112.
  unfold palindrome_scan_state_112 in Hstate.
  destruct Hstate as [[Hpal _] | [_ [j [Hj0 [Hji Hneq]]]]].
  - lia.
  - (* There's a mismatch at position j *)
    assert (Hjl : j < Zlength l) by lia.
    (* Build nth-level mismatch: nth (Z.to_nat j) l 0 <> nth (Z.to_nat j) (rev l) 0 *)
    assert (Hn : (Z.to_nat j < length l)%nat).
    { rewrite Zlength_correct in Hjl.
      assert (0 <= Z.of_nat (length l)) by lia.
      apply (proj1 (Z2Nat.inj_lt j (Z.of_nat (length l)) Hj0 H)) in Hjl.
      rewrite Nat2Z.id in Hjl. exact Hjl. }
    assert (Hrev_nth : nth (Z.to_nat j) (rev l) 0 = nth (length l - S (Z.to_nat j)) l 0).
    { apply rev_nth. exact Hn. }
    assert (Hconv : Z.of_nat (length l - S (Z.to_nat j)) = Zlength l - 1 - j).
    { rewrite Zlength_correct. rewrite Nat2Z.inj_sub. 2: lia. lia. }
    (* From Znth mismatch to nth mismatch *)
    unfold Znth in Hneq.
    rewrite <- Hconv in Hneq.
    rewrite Nat2Z.id in Hneq.
    rewrite <- Hrev_nth in Hneq.
    (* Hneq : nth (Z.to_nat j) l 0 <> nth (Z.to_nat j) (rev l) 0 *)
    (* If l = rev l, then nth (Z.to_nat j) l 0 = nth (Z.to_nat j) (rev l) 0, contradiction *)
    destruct (list_eqb Z.eqb l (rev l)) eqn:E.
    + exfalso.
      assert (Heq : l = rev l) by (apply list_eqb_Z_eq; exact E).
      assert (Hcontra : nth (Z.to_nat j) l 0 = nth (Z.to_nat j) (rev l) 0).
      { rewrite Heq at 2. rewrite rev_involutive. reflexivity. }
      exact (Hneq Hcontra).
    + reflexivity.
Qed.

Lemma c_string_Znth_inside_112 : forall str i d,
  0 <= i < string_length str ->
  Znth i (c_string str) d = Znth i str d.
Proof.
  exact c_string_Znth_inside.
Qed.
