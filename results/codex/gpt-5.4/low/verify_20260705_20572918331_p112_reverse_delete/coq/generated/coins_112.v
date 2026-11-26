Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition Zlength {A} (l : list A) : Z := Z.of_nat (length l).

Definition c_string (l : list Z) : list Z := l ++ [0].

Definition bool_row_112 (b : bool) : list Z :=
  if b then [84; 114; 117; 101; 0] else [70; 97; 108; 115; 101; 0].

Definition char_in_z_112 (x : Z) (l : list Z) : Prop := In x l.

Fixpoint existsb_z (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | h :: t => if Z.eqb x h then true else existsb_z x t
  end.

Fixpoint delete_chars_z (s c : list Z) : list Z :=
  match s with
  | [] => []
  | h :: t =>
      if existsb_z h c then delete_chars_z t c else h :: delete_chars_z t c
  end.

Definition pal_bool_112 (l : list Z) : bool :=
  forallb
    (fun i =>
       Z.eqb
         (nth (Z.to_nat i) l 0)
         (nth (Z.to_nat (Zlength l - 1 - i)) l 0))
    (map Z.of_nat (seq 0 (Z.to_nat (Zlength l / 2)))).

Definition reverse_delete_rows_112 (s c : list Z) : list (list Z) :=
  let filtered := delete_chars_z s c in
  [c_string filtered; bool_row_112 (pal_bool_112 filtered)].

Definition valid_reverse_delete_input_112 (s c : list Z) : Prop :=
  Forall (fun ch => 0 <= ch <= 127) s /\
  Forall (fun ch => 0 <= ch <= 127) c.

Definition problem_112_pre_z (s c : list Z) : Prop :=
  Forall (fun ch => 97 <= ch <= 122) s /\
  Forall (fun ch => 97 <= ch <= 122) c.

Definition problem_112_spec_z (s c : list Z) (output : list (list Z)) : Prop :=
  output = reverse_delete_rows_112 s c.

Definition filter_prefix_state_112 (s c : list Z) (i : Z) (filtered_l : list Z) : Prop :=
  filtered_l = delete_chars_z (firstn (Z.to_nat i) s) c.

Definition palindrome_prefix_ok (l : list Z) (i : Z) : Prop :=
  forall j, 0 <= j < i ->
    nth (Z.to_nat j) l 0 = nth (Z.to_nat (Zlength l - 1 - j)) l 0.

Definition palindrome_scan_state_112 (l : list Z) (i pal : Z) : Prop :=
  (pal = 1 /\ palindrome_prefix_ok l i) \/
  (pal = 0 /\ exists j, 0 <= j < i /\
      nth (Z.to_nat j) l 0 <> nth (Z.to_nat (Zlength l - 1 - j)) l 0).

Definition strchr_result (c_l : list Z) (ch ret c_pre : Z) : Prop :=
  (ret = 0 /\ ~ In ch c_l) \/ (ret <> 0 /\ In ch c_l).

Lemma Zlength_nonneg : forall A (l : list A), 0 <= Zlength l.
Proof. intros; unfold Zlength; lia. Qed.

Lemma firstn_Zlength_le : forall A (n : Z) (l : list A),
  0 <= n ->
  Zlength (firstn (Z.to_nat n) l) <= Zlength l.
Proof.
  intros. unfold Zlength. rewrite firstn_length. lia.
Qed.
