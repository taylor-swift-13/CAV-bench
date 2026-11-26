Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition char_in_z_112 (ch : Z) (c : list Z) : Prop :=
  In ch c.

Definition z_eqb (x y : Z) : bool :=
  if Z.eq_dec x y then true else false.

Fixpoint existsb_z (x : Z) (l : list Z) : bool :=
  match l with
  | nil => false
  | y :: ys => if Z.eq_dec x y then true else existsb_z x ys
  end.

Fixpoint filter_delete_z (s c : list Z) : list Z :=
  match s with
  | nil => nil
  | x :: xs =>
      if existsb_z x c then filter_delete_z xs c
      else x :: filter_delete_z xs c
  end.

Fixpoint list_eqb_z (l1 l2 : list Z) : bool :=
  match l1, l2 with
  | nil, nil => true
  | x :: xs, y :: ys => z_eqb x y && list_eqb_z xs ys
  | _, _ => false
  end.

Definition pal_bool_112 (s : list Z) : bool :=
  list_eqb_z s (rev s).

Definition bool_row_112 (b : bool) : list Z :=
  if b then [84; 114; 117; 101; 0] else [70; 97; 108; 115; 101; 0].

Definition reverse_delete_rows_112 (s c : list Z) : list (list Z) :=
  let filtered := filter_delete_z s c in
  [c_string filtered; bool_row_112 (pal_bool_112 filtered)].

Definition lower_ascii_string (s : list Z) : Prop :=
  forall i, 0 <= i < Zlength s -> 97 <= Znth i s 0 <= 122.

Definition valid_reverse_delete_input_112 (s c : list Z) : Prop :=
  lower_ascii_string s /\ lower_ascii_string c.

Definition problem_112_pre_z (s c : list Z) : Prop :=
  valid_reverse_delete_input_112 s c.

Definition problem_112_spec_z (s c : list Z) (output : list (list Z)) : Prop :=
  output = reverse_delete_rows_112 s c.

Definition filter_prefix_state_112
           (s c : list Z) (i : Z) (filtered : list Z) : Prop :=
  0 <= i <= Zlength s /\
  filtered = filter_delete_z (sublist 0 i s) c.

Definition symmetric_prefix_checked (s : list Z) (i : Z) : Prop :=
  forall j, 0 <= j < i -> Znth j s 0 = Znth (Zlength s - 1 - j) s 0.

Definition symmetric_prefix_failed (s : list Z) (i : Z) : Prop :=
  exists j, 0 <= j < i /\ Znth j s 0 <> Znth (Zlength s - 1 - j) s 0.

Definition palindrome_scan_state_112 (s : list Z) (i pal : Z) : Prop :=
  0 <= i <= Zlength s / 2 /\
  (pal = 1 -> symmetric_prefix_checked s i) /\
  (pal = 0 -> symmetric_prefix_failed s i) /\
  (pal = 0 \/ pal = 1).

Lemma filter_prefix_state_112_nil :
  forall s c, filter_prefix_state_112 s c 0 nil.
Proof.
  intros.
  unfold filter_prefix_state_112.
  split.
  - pose proof Zlength_nonneg s. lia.
  - rewrite sublist_nil. reflexivity. lia.
Qed.

