Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import SimpleC.StdLib.string_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Definition problem_125_pre_z (_ : list Z) : Prop := True.

Definition valid_split_words_input_125 (_ : list Z) : Prop := True.

Fixpoint contains_zb_125 (l : list Z) (x : Z) : bool :=
  match l with
  | [] => false
  | y :: ys => Z.eqb y x || contains_zb_125 ys x
  end.

Definition contains_z_125 (l : list Z) (x : Z) : Prop :=
  contains_zb_125 l x = true.

Definition word_payload_125 (l : list Z) (lo hi : Z) : list Z :=
  sublist lo hi l.

Definition word_row_125 (l : list Z) (lo hi : Z) : list Z :=
  c_string (word_payload_125 l lo hi).

Fixpoint split_scan_aux_125 (prefix : list Z) (sep : Z)
  : list (list Z) * list Z :=
  match prefix with
  | [] => ([], [])
  | c :: cs =>
      let '(rows, cur) := split_scan_aux_125 cs sep in
      if Z.eqb c sep then
        if Z.eqb (Zlength cur) 0 then (rows, [])
        else (c_string cur :: rows, [])
      else (rows, c :: cur)
  end.

Definition split_scan_aux_fwd_125 (prefix : list Z) (sep : Z)
  : list (list Z) * list Z :=
  let '(rows_rev, cur_rev) := split_scan_aux_125 (rev prefix) sep in
  (map (@rev Z) rows_rev, rev cur_rev).

Definition split_scan_current_125 (l : list Z) (i sep : Z) : list Z :=
  snd (split_scan_aux_fwd_125 (sublist 0 i l) sep).

Definition split_scan_rows_125 (l : list Z) (i sep : Z) : list (list Z) :=
  fst (split_scan_aux_fwd_125 (sublist 0 i l) sep).

Definition scan_start_125 (cur : list Z) (i : Z) : Z :=
  if Z.eqb (Zlength cur) 0 then -1 else i - Zlength cur.

Definition split_scan_state_125
  (l : list Z) (i start sep : Z) (rows : list (list Z)) : Prop :=
  0 <= i /\
  i <= Zlength l /\
  -1 <= start /\
  start < i /\
  Zlength rows <= i.

Definition split_output_rows_125 (l : list Z) (sep : Z) : list (list Z) :=
  let rows := split_scan_rows_125 l (Zlength l) sep in
  let cur := split_scan_current_125 l (Zlength l) sep in
  if Z.eqb (Zlength cur) 0 then rows else rows ++ [c_string cur].

Fixpoint split_words_rows_heap_125
  (ptrs : list Z) (rows : list (list Z)) : Assertion :=
  match ptrs, rows with
  | [], [] => emp
  | p :: ps, row :: rs =>
      CharArray.full p (Zlength row) row **
      split_words_rows_heap_125 ps rs
  | _, _ => emp
  end.

Definition is_target_lower_125 (c : Z) : bool :=
  Z.leb 97 c && Z.leb c 122 && Z.even c.

Definition odd_lower_prefix_125 (l : list Z) (i : Z) : Z :=
  Zlength (filter (fun c => is_target_lower_125 c) (sublist 0 i l)).

Definition odd_lower_count_125 (l : list Z) : Z :=
  odd_lower_prefix_125 l (Zlength l).

Definition decimal_len_z_125 (value : Z) : Z :=
  if Z.geb value 1000000000 then 10 else
  if Z.geb value 100000000 then 9 else
  if Z.geb value 10000000 then 8 else
  if Z.geb value 1000000 then 7 else
  if Z.geb value 100000 then 6 else
  if Z.geb value 10000 then 5 else
  if Z.geb value 1000 then 4 else
  if Z.geb value 100 then 3 else
  if Z.geb value 10 then 2 else 1.

Definition decimal_write_state_125
  (_value tmp pos digits : Z) (done : list Z) : Prop :=
  0 <= tmp /\
  Zlength done = digits - pos - 1.

Definition problem_125_spec_z
  (input : list Z) (output_rows : list (list Z)) : Prop :=
  if contains_zb_125 input 32 then
    output_rows = split_output_rows_125 input 32
  else if contains_zb_125 input 44 then
    output_rows = split_output_rows_125 input 44
  else
    exists digit_l,
      output_rows = [c_string digit_l] /\
      Zlength digit_l = decimal_len_z_125 (odd_lower_count_125 input).

Lemma contains_zb_125_true_of_nth :
  forall l x i,
    0 <= i < Zlength l ->
    Znth i l 0 = x ->
    contains_zb_125 l x = true.
Proof.
  induction l as [|a l IH]; intros x i Hi Hnth; simpl in *.
  - exfalso. rewrite Zlength_nil in Hi. lia.
  - destruct (Z.eq_dec i 0) as [->|Hneq].
    + simpl in Hnth. symmetry in Hnth. subst x. rewrite Z.eqb_refl. reflexivity.
    + assert (i > 0) by lia.
      rewrite Znth_cons in Hnth by lia.
      rewrite IH with (i := i - 1); auto.
      * destruct (Z.eqb a x); reflexivity.
      * rewrite Zlength_cons in Hi. lia.
Qed.

Lemma contains_zb_125_false_of_forall :
  forall l x,
    (forall i, 0 <= i < Zlength l -> Znth i l 0 <> x) ->
    contains_zb_125 l x = false.
Proof.
  intros l x Hall.
  induction l as [|a l IH]; simpl.
  - reflexivity.
  - assert (a <> x) as Ha.
    { apply (Hall 0). rewrite Zlength_cons. pose proof (Zlength_nonneg l). lia. }
    destruct (Z.eqb a x) eqn:Heq.
    { apply Z.eqb_eq in Heq. contradiction. }
    apply IH.
    intros i Hi.
    specialize (Hall (i + 1)).
    rewrite Znth_cons in Hall by lia.
    replace (i + 1 - 1) with i in Hall by lia.
    apply Hall.
    rewrite Zlength_cons. lia.
Qed.

Lemma strchr_result_nonzero_contains_125 :
  forall str c ret s,
    c <> 0 ->
    ret <> 0 ->
    strchr_result str c ret s ->
    contains_zb_125 str c = true.
Proof.
  intros str c ret s Hc Hret Hres.
  unfold strchr_result in Hres.
  destruct Hres as [[i [Hi [Hnth _]]]|[Hall [[Hcz _]|[_ Hzero]]]].
  - eapply contains_zb_125_true_of_nth; eauto.
  - congruence.
  - congruence.
Qed.

Lemma strchr_result_zero_not_contains_125 :
  forall str c s,
    c <> 0 ->
    strchr_result str c 0 s ->
    contains_zb_125 str c = false.
Proof.
  intros str c s Hc Hres.
  unfold strchr_result in Hres.
  destruct Hres as [[i Hi]|[Hall Htail]].
  - destruct Hi as [Hi Hrest].
    destruct Hrest as [_ Hrest].
    destruct Hrest as [_ Hret].
    congruence.
  - destruct Htail as [[Hcz _]|[_ Hzero]].
    + subst. contradiction.
    + eapply contains_zb_125_false_of_forall; eauto.
Qed.
