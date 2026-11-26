Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.

Import ListNotations.
Local Open Scope Z_scope.

Definition ascii_true_row_112 : list Z := [84; 114; 117; 101; 0].
Definition ascii_false_row_112 : list Z := [70; 97; 108; 115; 101; 0].

Definition bool_row_112 (b : bool) : list Z :=
  if b then ascii_true_row_112 else ascii_false_row_112.

Definition c_string (s : list Z) : list Z := s ++ [0].

Definition char_in_z_112 (x : Z) (l : list Z) : Prop := In x l.

Definition lowercase_char_112 (x : Z) : Prop := 97 <= x <= 122.

Definition valid_reverse_delete_input_112 (s c : list Z) : Prop :=
  Forall lowercase_char_112 s /\ Forall lowercase_char_112 c.

Fixpoint member_z_112 (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | h :: t => Z.eqb x h || member_z_112 x t
  end.

Fixpoint filter_delete_112 (s c : list Z) : list Z :=
  match s with
  | [] => []
  | h :: t =>
      if member_z_112 h c then filter_delete_112 t c else h :: filter_delete_112 t c
  end.

Fixpoint list_eqb_z_112 (l1 l2 : list Z) : bool :=
  match l1, l2 with
  | [], [] => true
  | x1 :: t1, x2 :: t2 => Z.eqb x1 x2 && list_eqb_z_112 t1 t2
  | _, _ => false
  end.

Definition pal_bool_112 (s : list Z) : bool :=
  list_eqb_z_112 s (rev s).

Definition reverse_delete_rows_112 (s c : list Z) : list (list Z) :=
  let filtered := filter_delete_112 s c in
  [c_string filtered; bool_row_112 (pal_bool_112 filtered)].

Definition problem_112_pre_z (s c : list Z) : Prop :=
  valid_reverse_delete_input_112 s c.

Definition problem_112_spec_z (s c : list Z) (rows : list (list Z)) : Prop :=
  rows = reverse_delete_rows_112 s c.

Definition filter_prefix_state_112 (s c : list Z) (i : Z) (filtered : list Z) : Prop :=
  0 <= i.

Definition pair_matches_prefix_112 (s : list Z) (i : Z) : Prop :=
  forall j, 0 <= j < i ->
    nth (Z.to_nat j) s 0 = nth (Z.to_nat (Zlength s - 1 - j)) s 0.

Definition pair_mismatch_prefix_112 (s : list Z) (i : Z) : Prop :=
  exists j, 0 <= j < i /\
    nth (Z.to_nat j) s 0 <> nth (Z.to_nat (Zlength s - 1 - j)) s 0.

Definition palindrome_scan_state_112 (filtered : list Z) (i pal : Z) : Prop :=
  0 <= i /\
  i <= Zlength filtered / 2 /\
  (pal = 0 \/ pal = 1).

Lemma Forall_Znth_range_112 :
  forall (P : Z -> Prop) (l : list Z) i d,
    Forall P l ->
    0 <= i < Zlength l ->
    P (Znth i l d).
Proof.
  intros P l i d HForall Hrange.
  apply Forall_forall with (x := Znth i l d) in HForall.
  2:{
    unfold Znth.
    apply nth_In.
    rewrite Zlength_correct in Hrange.
    lia.
  }
  exact HForall.
Qed.

Lemma c_string_Znth_eq_112 :
  forall s i d,
    0 <= i < Zlength s ->
    Znth i (c_string s) d = Znth i s d.
Proof.
  intros s i d Hi.
  unfold c_string.
  rewrite app_Znth1; lia.
Qed.

Lemma valid_reverse_delete_input_112_Znth_range :
  forall s c i,
    valid_reverse_delete_input_112 s c ->
    0 <= i < Zlength s ->
    97 <= Znth i (c_string s) 0 <= 122.
Proof.
  intros s c i [Hs _] Hi.
  rewrite c_string_Znth_eq_112 by exact Hi.
  eapply Forall_Znth_range_112 in Hs; [exact Hs | exact Hi].
Qed.
