(* coins_125.v - Mathematical predicates for p125_split_words verification *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From SimpleC.StdLib Require Import string_lib.

Import ListNotations.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

(* ===== Simple predicates ===== *)

Definition valid_split_words_input_125 (l: list Z) : Prop := True.

Definition problem_125_pre_z (l: list Z) : Prop := True.

Definition contains_z_125 (l: list Z) (x: Z) : Prop := In x l.

Definition contains_zb_125 (l: list Z) (x: Z) : bool :=
  existsb (fun y => Z.eqb y x) l.

(* ===== Substring operations ===== *)

Fixpoint take_Z_nat (n: nat) (l: list Z) : list Z :=
  match n, l with
  | O, _ => nil
  | _, nil => nil
  | S n', x :: xs => x :: take_Z_nat n' xs
  end.

Fixpoint drop_Z_nat (n: nat) (l: list Z) : list Z :=
  match n, l with
  | O, _ => l
  | _, nil => nil
  | S n', _ :: xs => drop_Z_nat n' xs
  end.

Definition take_Z (n: Z) (l: list Z) : list Z :=
  if Z.leb 0 n then take_Z_nat (Z.to_nat n) l else nil.

Definition drop_Z (n: Z) (l: list Z) : list Z :=
  if Z.leb 0 n then drop_Z_nat (Z.to_nat n) l else l.

Definition word_payload_125 (l: list Z) (start end_: Z) : list Z :=
  take_Z (end_ - start) (drop_Z start l).

Definition word_row_125 (l: list Z) (start end_: Z) : list Z :=
  word_payload_125 l start end_.

(* ===== Split on separator ===== *)
(* split_complete_words: split on separator, only complete words (before last sep run) *)
Fixpoint split_complete_words (sep: Z) (s: list Z) (current: list Z) : list (list Z) :=
  match s with
  | nil => nil
  | c :: rest =>
    if Z.eqb c sep then
      match current with
      | nil => split_complete_words sep rest nil
      | _ => rev current :: split_complete_words sep rest nil
      end
    else
      split_complete_words sep rest (c :: current)
  end.

(* split_on_sep_aux: split on separator, including last incomplete word *)
Fixpoint split_on_sep_aux (sep: Z) (s: list Z) (current: list Z) : list (list Z) :=
  match s with
  | nil =>
    match current with
    | nil => nil
    | _ => rev current :: nil
    end
  | c :: rest =>
    if Z.eqb c sep then
      match current with
      | nil => split_on_sep_aux sep rest nil
      | _ => rev current :: split_on_sep_aux sep rest nil
      end
    else
      split_on_sep_aux sep rest (c :: current)
  end.

Definition split_output_rows_125 (s: list Z) (sep: Z) : list (list Z) :=
  split_on_sep_aux sep s nil.

(* ===== Scan state ===== *)
(* split_scan_state_125(str_l, i, start, sep, output_rows):
   - output_rows = complete words from scanning str_l[0..i-1] on sep
   - start is the beginning of the current word (or -1 if not in a word) *)
Definition split_scan_state_125 (str_l: list Z) (i: Z) (start: Z) (sep: Z) (output_rows: list (list Z)) : Prop :=
  output_rows = split_complete_words sep (take_Z i str_l) nil.

(* ===== Current word ===== *)
(* split_scan_current_125(l, pos, sep): the current word at position pos
   = the substring from after the last separator to pos *)
Fixpoint last_sep_before_nat (sep: Z) (l: list Z) (idx: nat) (last: Z) : Z :=
  match l with
  | nil => last
  | c :: rest =>
    if Z.eqb c sep then last_sep_before_nat sep rest (S idx) (Z.of_nat idx)
    else last_sep_before_nat sep rest (S idx) last
  end.

Definition split_scan_current_125 (l: list Z) (pos: Z) (sep: Z) : list Z :=
  let last_sep := last_sep_before_nat sep (take_Z pos l) 0 (-1) in
  word_payload_125 l (last_sep + 1) pos.

(* ===== Odd lowercase count ===== *)
Definition is_odd_lower_125 (c: Z) : bool :=
  if andb (Z.leb 97 c) (Z.leb c 122) then
    Z.eqb (Z.modulo c 2) 0
  else false.

Definition odd_lower_count_125 (l: list Z) : Z :=
  Z.of_nat (List.length (filter is_odd_lower_125 l)).

Definition odd_lower_prefix_125 (l: list Z) (i: Z) : Z :=
  odd_lower_count_125 (take_Z i l).

(* ===== Decimal digits ===== *)
(* We don't define decimal_digits as a function; instead, problem_125_spec_z
   uses an existential to accept any valid digit list. *)

(* ===== Decimal write state ===== *)
(* decimal_write_state_125(value, tmp, pos, digits, done):
   - done is the list of digit chars written so far (positions pos+1 .. digits-1)
   - value = tmp * 10^Zlength(done) + digit_list_value(done) *)
Fixpoint digit_list_value (l: list Z) : Z :=
  match l with
  | nil => 0
  | d :: rest => (d - 48) * (10 ^ (Zlength rest)) + digit_list_value rest
  end.

Definition decimal_write_state_125 (value tmp pos digits: Z) (done: list Z) : Prop :=
  Zlength done = digits - pos - 1 /\
  value = tmp * (10 ^ (Zlength done)) + digit_list_value done /\
  (forall c, In c done -> 48 <= c /\ c <= 57).

(* ===== Helper lemmas ===== *)

(* strchr_result <-> contains_zb_125 connection *)

Lemma nth_in_list : forall (A: Type) (n: nat) (l: list A) (d: A),
  (n < length l)%nat -> In (nth n l d) l.
Proof.
  intros A n. induction n; intros l d H.
  - destruct l as [| x xs].
    + simpl in H. inversion H.
    + simpl. left. reflexivity.
  - destruct l as [| x xs].
    + simpl in H. inversion H.
    + simpl. right. apply IHn. simpl in H. lia.
Qed.

Lemma strchr_result_found_to_contains :
  forall str c ret s,
    strchr_result str c ret s -> ret <> 0 -> c <> 0 -> s <> 0 ->
    contains_zb_125 str c = true.
Proof.
  intros str c ret s Hstr Hret Hc Hs.
  unfold strchr_result in Hstr.
  unfold contains_zb_125.
  destruct Hstr as [ [i [Hrange [Heq [Hbefore Hret']]]] | [Hnotfound [ [Hc0 Hret'] | [Hcne Hret'] ] ] ].
  - (* Found at position i *)
    apply existsb_exists.
    assert (In c str).
    { unfold Znth in Heq. rewrite <- Heq.
      apply nth_in_list.
      assert (Hsl: string_lib.string_length str = Z.of_nat (length str)).
      { exact (Zlength_correct str). }
      rewrite Hsl in Hrange.
      assert ((Z.to_nat i < length str)%nat).
      { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
      assumption. }
    exists c. split; [assumption |]. apply Z.eqb_refl.
  - exfalso. apply Hc. exact Hc0.
  - exfalso. apply Hret. exact Hret'.
Qed.

Lemma in_to_Znth :
  forall (l: list Z) (x: Z),
    In x l -> exists k, 0 <= k < Zlength l /\ Znth k l 0 = x.
Proof.
  intros l. induction l; intros x Hin.
  - simpl in Hin. inversion Hin.
  - simpl in Hin. destruct Hin as [Heq | Hin'].
    + exists 0. split.
      * split; [lia |].
        assert (0 <= Zlength l).
        { rewrite Zlength_correct. apply Nat2Z.is_nonneg. }
        assert (Zlength (a :: l) = Zlength l + 1).
        { rewrite !Zlength_correct. change (length (a :: l)) with (S (length l)).
          rewrite Nat2Z.inj_succ. lia. }
        lia.
      * unfold Znth. subst x. reflexivity.
    + destruct (IHl x Hin') as [k [Hk Hkval]].
      exists (k + 1). split.
      * split; [lia |].
        assert (Zlength (a :: l) = Zlength l + 1).
        { rewrite !Zlength_correct. change (length (a :: l)) with (S (length l)).
          rewrite Nat2Z.inj_succ. lia. }
        lia.
      * unfold Znth in *.
        assert (Z.to_nat (k + 1) = (Z.to_nat k + 1)%nat).
        { apply Z2Nat.inj_add; lia. }
        rewrite H. rewrite Nat.add_1_r. simpl. exact Hkval.
Qed.

Lemma strchr_result_notfound_to_contains :
  forall str c ret s,
    strchr_result str c ret s -> ret = 0 -> c <> 0 -> 0 < s ->
    contains_zb_125 str c = false.
Proof.
  intros str c ret s Hstr Hret Hc Hs.
  unfold strchr_result in Hstr.
  unfold contains_zb_125.
  destruct Hstr as [ [i [Hrange [Heq [Hbefore Hret']]]] | [Hnotfound [ [Hc0 Hret'] | [Hcne Hret'] ] ] ].
  - exfalso. rewrite Hret in Hret'. lia.
  - exfalso. apply Hc. exact Hc0.
  - (* Not found, c <> 0, ret = 0 *)
    destruct (existsb (fun y => Z.eqb y c) str) eqn:E.
    + exfalso.
      apply existsb_exists in E.
      destruct E as [x [Hin Hxeq]].
      apply Z.eqb_eq in Hxeq. subst x.
      destruct (in_to_Znth str c Hin) as [k [Hk Hkval]].
      specialize (Hnotfound k Hk).
      apply Hnotfound. exact Hkval.
    + reflexivity.
Qed.

(* decimal_write_state_125 initial state *)
Lemma decimal_write_state_init :
  forall value digits,
    0 <= value -> 1 <= digits ->
    decimal_write_state_125 value value (digits - 1) digits nil.
Proof.
  intros value digits Hval Hdigits.
  unfold decimal_write_state_125.
  assert (Zlennil: Zlength (@nil Z) = 0) by reflexivity.
  assert (dlvnil: digit_list_value (@nil Z) = 0) by reflexivity.
  split; [rewrite Zlennil; lia |].
  split; [rewrite Zlennil, dlvnil; simpl; lia |].
  intros c Hc. simpl in Hc. contradiction.
Qed.

(* decimal_write_state_125 step *)
Lemma decimal_write_state_step :
  forall value tmp pos digits done,
    decimal_write_state_125 value tmp pos digits done ->
    pos >= 0 ->
    decimal_write_state_125 value (tmp / 10) (pos - 1) digits
      ((48 + (tmp mod 10)) :: done).
Proof.
  intros value tmp pos digits done [Hlen [Hval Hdigits]] Hpos.
  unfold decimal_write_state_125.
  assert (Zlencons: Zlength ((48 + (tmp mod 10)) :: done) = Zlength done + 1).
  { rewrite !Zlength_correct. change (length ((48 + (tmp mod 10)) :: done)) with (S (length done)). rewrite Nat2Z.inj_succ. lia. }
  assert (Zlencons' : Zlength done = digits - pos - 1) by exact Hlen.
  split.
  - rewrite Zlencons, Zlencons'. lia.
  - split.
    + rewrite Zlencons.
      assert (Hdlv: digit_list_value ((48 + (tmp mod 10)) :: done) = (48 + (tmp mod 10) - 48) * 10 ^ (Zlength done) + digit_list_value done) by reflexivity.
      rewrite Hdlv.
      rewrite Hval.
      assert (Hdiv: tmp = tmp / 10 * 10 + tmp mod 10).
      { rewrite (Z.mul_comm (tmp / 10) 10). apply Z.div_mod. lia. }
      assert (Hmod: 0 <= tmp mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (Hpow: 10 ^ (Zlength done + 1) = 10 * 10 ^ Zlength done).
      { rewrite Z.pow_add_r, Z.pow_1_r. lia. }
      rewrite Hpow.
      replace (48 + tmp mod 10 - 48) with (tmp mod 10) by lia.
      rewrite Hdiv at 1.
      rewrite (Z.mul_assoc (tmp / 10) 10 (10 ^ Zlength done)).
      nia.
    + simpl. intros c [Hc | Hc].
      * subst c. assert (0 <= tmp mod 10 < 10) by (apply Z.mod_pos_bound; lia). split; lia.
      * apply Hdigits. assumption.
Qed.

(* Problem spec from split output *)
Lemma problem_125_spec_z_from_split_space :
  forall str_l output,
    contains_zb_125 str_l 32 = true ->
    output = split_output_rows_125 str_l 32 ->
    problem_125_spec_z str_l output.
Proof.
  intros str_l output H H'. left. split; assumption.
Qed.

Lemma problem_125_spec_z_from_split_comma :
  forall str_l output,
    contains_zb_125 str_l 32 = false ->
    contains_zb_125 str_l 44 = true ->
    output = split_output_rows_125 str_l 44 ->
    problem_125_spec_z str_l output.
Proof.
  intros str_l output H1 H2 H3. right. left. split; [assumption |]. split; [assumption | assumption].
Qed.

Lemma problem_125_spec_z_from_count :
  forall str_l digit_l,
    contains_zb_125 str_l 32 = false ->
    contains_zb_125 str_l 44 = false ->
    Zlength digit_l >= 1 ->
    (forall c, In c digit_l -> 48 <= c /\ c <= 57) ->
    digit_list_value digit_l = odd_lower_count_125 str_l ->
    problem_125_spec_z str_l (digit_l :: nil).
Proof.
  intros str_l digit_l H1 H2 H3 H4 H5. right. right.
  split; [assumption |]. split; [assumption |].
  exists digit_l. split; [assumption |]. split; [assumption |].
  split; [assumption | reflexivity].
Qed.

(* split_scan_state_125 initial state *)
Lemma split_scan_state_init :
  forall str_l sep,
    split_scan_state_125 str_l 0 (-1) sep nil.
Proof.
  intros str_l sep.
  unfold split_scan_state_125.
  unfold split_complete_words.
  simpl. reflexivity.
Qed.

(* split_words_rows_heap_125 nil case *)
Lemma split_words_rows_heap_125_nil :
  split_words_rows_heap_125 nil nil = emp.
Proof.
  reflexivity.
Qed.

(* split_words_rows_heap_125 cons case *)
Lemma split_words_rows_heap_125_cons :
  forall p ps r rs,
    split_words_rows_heap_125 (p :: ps) (r :: rs) =
      CharArray.full p (Zlength r + 1) (c_string r) ** split_words_rows_heap_125 ps rs.
Proof.
  reflexivity.
Qed.

(* ===== Problem spec ===== *)
Definition problem_125_spec_z (s: list Z) (output: list (list Z)) : Prop :=
  (contains_zb_125 s 32 = true /\ output = split_output_rows_125 s 32) \/
  (contains_zb_125 s 32 = false /\ contains_zb_125 s 44 = true /\ output = split_output_rows_125 s 44) \/
  (contains_zb_125 s 32 = false /\ contains_zb_125 s 44 = false /\
   exists dl,
     Zlength dl >= 1 /\
     (forall c, In c dl -> 48 <= c /\ c <= 57) /\
     digit_list_value dl = odd_lower_count_125 s /\
     output = dl :: nil).

(* ===== Heap assertion for output rows ===== *)
Fixpoint split_words_rows_heap_125 (ptrs: list Z) (rows: list (list Z)) : Assertion :=
  match ptrs, rows with
  | nil, nil => emp
  | p :: ps, r :: rs =>
      CharArray.full p (Zlength r + 1) (c_string r) ** split_words_rows_heap_125 ps rs
  | _, _ => emp
  end.
