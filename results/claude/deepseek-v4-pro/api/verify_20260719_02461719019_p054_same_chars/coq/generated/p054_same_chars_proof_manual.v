Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260719_02461719019_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

(* ---- Helper lemmas ---- *)

Lemma list_ascii_of_string_of_list : forall l,
  list_ascii_of_string (string_of_list l) = map ascii_of l.
Proof.
  induction l; simpl; auto.
  rewrite IHl. reflexivity.
Qed.

Lemma Znth_In : forall {A} (d: A) (l: list A) (i: Z),
  0 <= i < Zlength l ->
  In (Znth i l d) l.
Proof.
  intros A d l i Hrange.
  unfold Znth.
  rewrite Zlength_correct in Hrange.
  apply nth_In.
  lia.
Qed.

Lemma In_Znth : forall {A} (d: A) (l: list A) (x: A),
  In x l ->
  exists i, 0 <= i < Zlength l /\ Znth i l d = x.
Proof.
  intros A d l x Hin.
  apply In_nth with (d := d) in Hin.
  destruct Hin as [n [Hn Hnth]].
  exists (Z.of_nat n).
  rewrite Zlength_correct.
  split; [lia |].
  unfold Znth.
  rewrite Nat2Z.id.
  exact Hnth.
Qed.

Lemma Znth_app_single_id : forall {A} (d: A) (l: list A) (i: Z),
  0 <= i < Zlength l ->
  Znth i (l ++ d :: nil) d = Znth i l d.
Proof.
  intros A d l i Hrange.
  unfold Znth.
  rewrite Zlength_correct in Hrange.
  assert (Hnat : (Z.to_nat i < length l)%nat) by lia.
  apply app_nth1; auto.
Qed.

Lemma same_chars_prefix_step : forall i l0 l1,
  same_chars_prefix i l0 l1 ->
  char_in (Znth i l0 0) l1 ->
  same_chars_prefix (i + 1) l0 l1.
Proof.
  unfold same_chars_prefix, char_in.
  intros i l0 l1 Hprefix Hchar k Hk.
  assert (Hk' : 0 <= k < i \/ k = i) by lia.
  destruct Hk' as [Hk_lt | Hk_eq].
  - apply Hprefix. lia.
  - subst k. exact Hchar.
Qed.

Lemma same_chars_all_implies_subset : forall l0 l1,
  same_chars_all l0 l1 ->
  (forall x, In x l0 -> In x l1).
Proof.
  unfold same_chars_all, same_chars_prefix, char_in.
  intros l0 l1 Hall x Hin.
  apply In_Znth with (d := 0) in Hin.
  destruct Hin as [i [Hi Hznth]].
  rewrite <- Hznth.
  apply (Hall i).
  exact Hi.
Qed.

Lemma ascii_set_equiv_from_same_chars : forall l0 l1,
  same_chars_all l0 l1 ->
  same_chars_all l1 l0 ->
  (forall c, In c (list_ascii_of_string (string_of_list l0)) <-> In c (list_ascii_of_string (string_of_list l1))).
Proof.
  intros l0 l1 Hall0 Hall1 c.
  rewrite !list_ascii_of_string_of_list.
  rewrite !in_map_iff.
  split.
  - intros [x [Hasc Hin]].
    pose proof (same_chars_all_implies_subset l0 l1 Hall0) as Hsub0.
    specialize (Hsub0 x Hin).
    exists x; split; auto.
  - intros [x [Hasc Hin]].
    pose proof (same_chars_all_implies_subset l1 l0 Hall1) as Hsub1.
    specialize (Hsub1 x Hin).
    exists x; split; auto.
Qed.

Lemma ascii_of_inj_range : forall x y,
  0 <= x < 256 ->
  0 <= y < 256 ->
  ascii_of x = ascii_of y ->
  x = y.
Proof.
  intros x y Hx Hy Hasc.
  unfold ascii_of in Hasc.
  assert (Hx_nat : (Z.to_nat x < 256)%nat) by lia.
  assert (Hy_nat : (Z.to_nat y < 256)%nat) by lia.
  pose proof (nat_ascii_embedding (Z.to_nat x) Hx_nat) as Hnatx.
  pose proof (nat_ascii_embedding (Z.to_nat y) Hy_nat) as Hnaty.
  apply (f_equal nat_of_ascii) in Hasc.
  rewrite Hnatx, Hnaty in Hasc.
  lia.
Qed.

Lemma ascii_set_not_equiv_from_char_in_only_one : forall l0 l1 x,
  ascii_range l0 ->
  ascii_range l1 ->
  In x l0 ->
  ~ In x l1 ->
  ~ (forall c, In c (list_ascii_of_string (string_of_list l0)) <-> In c (list_ascii_of_string (string_of_list l1))).
Proof.
  intros l0 l1 x Hrange0 Hrange1 Hin0 Hnotin1 Huniv.
  set (c := ascii_of x).
  assert (Hin_c_l0 : In c (list_ascii_of_string (string_of_list l0))).
  { rewrite list_ascii_of_string_of_list. rewrite in_map_iff. unfold c. exists x; split; auto. }
  assert (Hnotin_c_l1 : ~ In c (list_ascii_of_string (string_of_list l1))).
  { rewrite list_ascii_of_string_of_list. rewrite in_map_iff.
    intros [y [Hasc_y Hy_in]].
    apply Hnotin1.
    apply In_Znth with (d := 0) in Hin0.
    destruct Hin0 as [i [Hi Hznth]].
    assert (Hx_range : 0 <= x < 256).
    { rewrite <- Hznth. unfold ascii_range in Hrange0. apply Hrange0. exact Hi. }
    apply In_Znth with (d := 0) in Hy_in.
    destruct Hy_in as [j [Hj Hznth']].
    assert (Hy_range : 0 <= y < 256).
    { rewrite <- Hznth'. unfold ascii_range in Hrange1. apply Hrange1. exact Hj. }
    unfold c in Hasc_y.
    apply ascii_of_inj_range in Hasc_y; auto.
    subst y.
    apply Znth_In with (d := 0) in Hj.
    rewrite Hznth' in Hj.
    exact Hj. }
  specialize (Huniv c).
  destruct Huniv as [Hforward _].
  apply Hnotin_c_l1. apply Hforward. exact Hin_c_l0.
Qed.

Lemma no_zero_extract : forall l n,
  no_zero l ->
  Zlength l = n ->
  0 < n /\
  (forall k, 0 <= k < n -> Znth k l 0 <> 0) /\
  Znth 0 l 0 <> 0 /\
  Znth (n - 1) l 0 <> 0.
Proof.
  unfold no_zero.
  intros l n [Hpos Hnozero] Hlen.
  assert (Hnpos : 0 < n) by lia.
  split; [lia |].
  split.
  - intros k Hk. apply Hnozero. lia.
  - split.
    + apply Hnozero. lia.
    + destruct (Z.eq_dec n 1) as [Hn1 | Hn1].
      * subst n. apply Hnozero. lia.
      * apply Hnozero. lia.
Qed.

(* Tactic to solve simple pure subgoals: try lia, try auto,
   try unfolding same_chars_prefix/char_in and using lia *)
Ltac solve_pure_simple :=
  dump_pre_spatial;
  first [ lia
        | assumption
        | (unfold same_chars_prefix, char_in, no_zero, ascii_range; intros; try lia; try assumption) ].

(* ---- Main proofs ---- *)

(* entail_wit_1: loop 1 init
   H: retval_2=n1, H0: forall k Znth(l1), H1: 0<=n0+1, H2: retval=n0,
   H3: forall k Znth(l0), H4: 0<=n1+1, H5: 0<=n0, H6: n0<INT_MAX,
   H7: 0<=n1, H8: n1<INT_MAX, H9: Zlength l0=n0, H10: Zlength l1=n1,
   H11: problem_54_pre, H12: ascii_range l0, H13: ascii_range l1,
   H14: no_zero l0, H15: no_zero l1 *)
Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
    subst retval. subst retval_2. cancel.
  - split_pures; solve_pure_simple.
Qed.

(* entail_wit_2: loop 1 step
   H: retval<>0, H0: forall k Znth(l1), H1: retval<>0, H2: char_in (Znth i (l0++0::nil) 0) l1,
   H3: 0<=n0+1, H4: 0<=n1+1, H5: i<n0, H6: 0<=i, H7: i<=n0,
   H8: 0<=n0, H9: n0<INT_MAX, H10: 0<=n1, H11: n1<INT_MAX,
   H12: Zlength l0=n0, H13: Zlength l1=n1, H14: same_chars_prefix i l0 l1,
   H15: ascii_range l0, H16: ascii_range l1, H17: no_zero l0, H18: no_zero l1 *)
Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { solve_pure_simple. } (* 0 <= i+1 *)
    { solve_pure_simple. } (* i+1 <= n0 *)
    { solve_pure_simple. } (* 0 <= n0 *)
    { solve_pure_simple. } (* n0 < INT_MAX *)
    { solve_pure_simple. } (* 0 <= n1 *)
    { solve_pure_simple. } (* n1 < INT_MAX *)
    { solve_pure_simple. } (* Zlength l0 = n0 *)
    { solve_pure_simple. } (* Zlength l1 = n1 *)
    { dump_pre_spatial.                                           (* same_chars_prefix (i+1) l0 l1 *)
      rewrite (Znth_app_single_id 0 l0 i) in H2 by lia.
      apply same_chars_prefix_step; auto. }
    { solve_pure_simple. } (* ascii_range l0 *)
    { solve_pure_simple. } (* ascii_range l1 *)
    { solve_pure_simple. } (* no_zero l0 *)
    { solve_pure_simple. } (* no_zero l1 *)
Qed.

(* entail_wit_3: loop 1 exit -> loop 2 init
   H: i>=n0, H0: 0<=i, H1: i<=n0, H2: 0<=n0, H3: n0<INT_MAX,
   H4: 0<=n1, H5: n1<INT_MAX, H6: Zlength l0=n0, H7: Zlength l1=n1,
   H8: same_chars_prefix i l0 l1, H9: ascii_range l0, H10: ascii_range l1,
   H11: no_zero l0, H12: no_zero l1 *)
Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { solve_pure_simple. } (* 0 <= 0 *)
    { solve_pure_simple. } (* 0 <= n1 *)
    { solve_pure_simple. } (* 0 <= n0 *)
    { solve_pure_simple. } (* n0 < INT_MAX *)
    { solve_pure_simple. } (* 0 <= n1 *)
    { solve_pure_simple. } (* n1 < INT_MAX *)
    { solve_pure_simple. } (* Zlength l0 = n0 *)
    { solve_pure_simple. } (* Zlength l1 = n1 *)
    { dump_pre_spatial.                                           (* same_chars_all l0 l1 *)
      unfold same_chars_all.
      assert (i = n0) by lia. subst i.
      rewrite H6. exact H8. }
    { solve_pure_simple. } (* same_chars_prefix 0 l1 l0 *)
    { solve_pure_simple. } (* ascii_range l0 *)
    { solve_pure_simple. } (* ascii_range l1 *)
    { solve_pure_simple. } (* no_zero l0 *)
    { solve_pure_simple. } (* no_zero l1 *)
Qed.

(* entail_wit_4: loop 2 step
   H: retval<>0, H0: forall k Znth(l0), H1: retval<>0, H2: char_in (Znth i (l1++0::nil) 0) l0,
   H3: 0<=n1+1, H4: 0<=n0+1, H5: i<n1, H6: 0<=i, H7: i<=n1,
   H8: 0<=n0, H9: n0<INT_MAX, H10: 0<=n1, H11: n1<INT_MAX,
   H12: Zlength l0=n0, H13: Zlength l1=n1, H14: same_chars_all l0 l1,
   H15: same_chars_prefix i l1 l0, H16: ascii_range l0, H17: ascii_range l1,
   H18: no_zero l0, H19: no_zero l1 *)
Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { solve_pure_simple. } (* 0 <= i+1 *)
    { solve_pure_simple. } (* i+1 <= n1 *)
    { solve_pure_simple. } (* 0 <= n0 *)
    { solve_pure_simple. } (* n0 < INT_MAX *)
    { solve_pure_simple. } (* 0 <= n1 *)
    { solve_pure_simple. } (* n1 < INT_MAX *)
    { solve_pure_simple. } (* Zlength l0 = n0 *)
    { solve_pure_simple. } (* Zlength l1 = n1 *)
    { solve_pure_simple. } (* same_chars_all l0 l1 *)
    { dump_pre_spatial.                                           (* same_chars_prefix (i+1) l1 l0 *)
      rewrite (Znth_app_single_id 0 l1 i) in H2 by lia.
      apply same_chars_prefix_step; auto. }
    { solve_pure_simple. } (* ascii_range l0 *)
    { solve_pure_simple. } (* ascii_range l1 *)
    { solve_pure_simple. } (* no_zero l0 *)
    { solve_pure_simple. } (* no_zero l1 *)
Qed.

(* return_wit_1: return 1
   H: i>=n1, H0: 0<=i, H1: i<=n1, H2: 0<=n0, H3: n0<INT_MAX,
   H4: 0<=n1, H5: n1<INT_MAX, H6: Zlength l0=n0, H7: Zlength l1=n1,
   H8: same_chars_all l0 l1, H9: same_chars_prefix i l1 l0,
   H10: ascii_range l0, H11: ascii_range l1, H12: no_zero l0, H13: no_zero l1 *)
Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { dump_pre_spatial.                                           (* problem_54_spec l0 l1 1 *)
      unfold problem_54_spec.
      assert (Hbool : bool_of 1 = true).
      { unfold bool_of. apply Z.eqb_eq. lia. }
      rewrite Hbool.
      assert (Hi_eq : i = n1) by lia.
      assert (same_chars_all l1 l0).
      { unfold same_chars_all. rewrite H7. rewrite <- Hi_eq. exact H9. }
      split.
      - intros _. apply ascii_set_equiv_from_same_chars; auto.
      - intros _. reflexivity. }
    { dump_pre_spatial.                                           (* forall k Znth (l0) *)
      unfold no_zero in H12. destruct H12 as [Hlen_pos Hnozero].
      rewrite H6 in Hnozero. exact Hnozero. }
    { dump_pre_spatial.                                           (* forall k Znth (l1) *)
      unfold no_zero in H13. destruct H13 as [Hlen_pos Hnozero].
      rewrite H7 in Hnozero. exact Hnozero. }
Qed.

(* return_wit_2: return 0 from loop 2
   H: retval=0, H0: retval=0, H1: ~char_in (Znth i (l1++0::nil) 0) l0,
   H2: 0<=n1+1, H3: 0<=n0+1, H4: i<n1, H5: 0<=i, H6: i<=n1,
   H7: 0<=n0, H8: n0<INT_MAX, H9: 0<=n1, H10: n1<INT_MAX,
   H11: Zlength l0=n0, H12: Zlength l1=n1, H13: same_chars_all l0 l1,
   H14: same_chars_prefix i l1 l0, H15: ascii_range l0, H16: ascii_range l1,
   H17: no_zero l0, H18: no_zero l1 *)
Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { dump_pre_spatial.                                           (* problem_54_spec l0 l1 0 *)
      unfold problem_54_spec.
      assert (Hbool : bool_of 0 = false).
      { unfold bool_of. apply Z.eqb_neq. lia. }
      rewrite Hbool.
      split; [intros Hfalse; discriminate Hfalse | ].
      intros Huniv.
      set (x := Znth i (l1 ++ 0 :: nil) 0).
      assert (Hx_l1 : x = Znth i l1 0).
      { unfold x. apply Znth_app_single_id. lia. }
      unfold x in H1.
      assert (Hin_x_l1 : In x l1).
      { rewrite Hx_l1. apply Znth_In with (d := 0). lia. }
      unfold char_in in H1.
      exfalso.
      apply (ascii_set_not_equiv_from_char_in_only_one l1 l0 x H16 H15 Hin_x_l1 H1).
      intros c. destruct (Huniv c) as [Hfw Hrev]. split; auto. }
    { dump_pre_spatial.                                           (* forall k Znth (l0) *)
      unfold no_zero in H17. destruct H17 as [Hlen_pos Hnozero].
      rewrite H11 in Hnozero. exact Hnozero. }
    { dump_pre_spatial.                                           (* forall k Znth (l1) *)
      unfold no_zero in H18. destruct H18 as [Hlen_pos Hnozero].
      rewrite H12 in Hnozero. exact Hnozero. }
Qed.

(* return_wit_3: return 0 from loop 1
   H: retval=0, H0: retval=0, H1: ~char_in (Znth i (l0++0::nil) 0) l1,
   H2: 0<=n0+1, H3: 0<=n1+1, H4: i<n0, H5: 0<=i, H6: i<=n0,
   H7: 0<=n0, H8: n0<INT_MAX, H9: 0<=n1, H10: n1<INT_MAX,
   H11: Zlength l0=n0, H12: Zlength l1=n1, H13: same_chars_prefix i l0 l1,
   H14: ascii_range l0, H15: ascii_range l1, H16: no_zero l0, H17: no_zero l1 *)
Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { dump_pre_spatial.                                           (* problem_54_spec l0 l1 0 *)
      unfold problem_54_spec.
      assert (Hbool : bool_of 0 = false).
      { unfold bool_of. apply Z.eqb_neq. lia. }
      rewrite Hbool.
      split; [intros Hfalse; discriminate Hfalse | ].
      intros Huniv.
      set (x := Znth i (l0 ++ 0 :: nil) 0).
      assert (Hx_l0 : x = Znth i l0 0).
      { unfold x. apply Znth_app_single_id. lia. }
      unfold x in H1.
      assert (Hin_x_l0 : In x l0).
      { rewrite Hx_l0. apply Znth_In with (d := 0). lia. }
      unfold char_in in H1.
      exfalso.
      apply (ascii_set_not_equiv_from_char_in_only_one l0 l1 x H14 H15 Hin_x_l0 H1).
      exact Huniv. }
    { dump_pre_spatial.                                           (* forall k Znth (l0) *)
      unfold no_zero in H16. destruct H16 as [Hlen_pos Hnozero].
      rewrite H11 in Hnozero. exact Hnozero. }
    { dump_pre_spatial.                                           (* forall k Znth (l1) *)
      unfold no_zero in H17. destruct H17 as [Hlen_pos Hnozero].
      rewrite H12 in Hnozero. exact Hnozero. }
Qed.

(* partial_solve_wit_1_pure: no_zero l0 extraction
   H: 0<=n0, H0: n0<INT_MAX, H1: 0<=n1, H2: n1<INT_MAX,
   H3: Zlength l0=n0, H4: Zlength l1=n1, H5: problem_54_pre,
   H6: ascii_range l0, H7: ascii_range l1, H8: no_zero l0, H9: no_zero l1 *)
Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process.
  rewrite <- (sepcon_emp_equiv ( “ 0 <= n0 ” &&
    (“ n0 < 2147483647 ” &&
    (“ Zlength l0 = n0 ” &&
    (“ forall k : Z, 0 <= k < n0 -> Znth k l0 0 <> 0 ” &&
    “ Znth 0 l0 0 <> 0 /\ Znth (n0 - 1) l0 0 <> 0 ”))))).
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
    cancel.
  - split_pures.
    { solve_pure_simple. } (* 0 <= n0 *)
    { solve_pure_simple. } (* n0 < INT_MAX *)
    { solve_pure_simple. } (* Zlength l0 = n0 *)
    { dump_pre_spatial.                                           (* forall k, Znth k l0 0 <> 0 *)
      apply no_zero_extract in H8; auto.
      destruct H8 as [Hpos [Hforall [Hzero Hlast]]].
      exact Hforall. }
    { dump_pre_spatial.                                           (* Znth 0 <> 0 /\ Znth (n0-1) <> 0 *)
      apply no_zero_extract in H8; auto.
      destruct H8 as [Hpos [Hforall [Hzero Hlast]]].
      split; auto. }
Qed.

(* partial_solve_wit_2_pure: no_zero l1 extraction
   H: retval=n0, H0: forall k Znth(l0), H1: 0<=n1+1,
   H2: 0<=n0, H3: n0<INT_MAX, H4: 0<=n1, H5: n1<INT_MAX,
   H6: Zlength l0=n0, H7: Zlength l1=n1, H8: problem_54_pre,
   H9: ascii_range l0, H10: ascii_range l1, H11: no_zero l0, H12: no_zero l1 *)
Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { solve_pure_simple. } (* 0 <= n1 *)
    { solve_pure_simple. } (* n1 < INT_MAX *)
    { solve_pure_simple. } (* Zlength l1 = n1 *)
    { dump_pre_spatial.                                           (* forall k, Znth k l1 0 <> 0 *)
      apply no_zero_extract in H12; auto.
      destruct H12 as [Hpos [Hforall [Hzero Hlast]]].
      exact Hforall. }
    { dump_pre_spatial.                                           (* Znth 0 <> 0 /\ Znth (n1-1) <> 0 *)
      apply no_zero_extract in H12; auto.
      destruct H12 as [Hpos [Hforall [Hzero Hlast]]].
      split; auto. }
Qed.

(* partial_solve_wit_4_pure: no_zero l1 extraction (in loop 1 context)
   H: 0<=n1+1, H0: i<n0, H1: 0<=i, H2: i<=n0, H3: 0<=n0, H4: n0<INT_MAX,
   H5: 0<=n1, H6: n1<INT_MAX, H7: Zlength l0=n0, H8: Zlength l1=n1,
   H9: same_chars_prefix i l0 l1, H10: ascii_range l0, H11: ascii_range l1,
   H12: no_zero l0, H13: no_zero l1 *)
Lemma proof_of_p054_same_chars_partial_solve_wit_4_pure : p054_same_chars_partial_solve_wit_4_pure.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { solve_pure_simple. } (* 0 <= n1 *)
    { solve_pure_simple. } (* n1 < INT_MAX *)
    { solve_pure_simple. } (* Zlength l1 = n1 *)
    { dump_pre_spatial.                                           (* forall k, Znth k l1 0 <> 0 *)
      apply no_zero_extract in H13; auto.
      destruct H13 as [Hpos [Hforall [Hzero Hlast]]].
      exact Hforall. }
    { dump_pre_spatial.                                           (* Znth 0 <> 0 /\ Znth (n1-1) <> 0 *)
      apply no_zero_extract in H13; auto.
      destruct H13 as [Hpos [Hforall [Hzero Hlast]]].
      split; auto. }
Qed.

(* partial_solve_wit_6_pure: no_zero l0 extraction (in loop 2 context)
   H: 0<=n0+1, H0: i<n1, H1: 0<=i, H2: i<=n1, H3: 0<=n0, H4: n0<INT_MAX,
   H5: 0<=n1, H6: n1<INT_MAX, H7: Zlength l0=n0, H8: Zlength l1=n1,
   H9: same_chars_all l0 l1, H10: same_chars_prefix i l1 l0,
   H11: ascii_range l0, H12: ascii_range l1, H13: no_zero l0, H14: no_zero l1 *)
Lemma proof_of_p054_same_chars_partial_solve_wit_6_pure : p054_same_chars_partial_solve_wit_6_pure.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    { solve_pure_simple. } (* 0 <= n0 *)
    { solve_pure_simple. } (* n0 < INT_MAX *)
    { solve_pure_simple. } (* Zlength l0 = n0 *)
    { dump_pre_spatial.                                           (* forall k, Znth k l0 0 <> 0 *)
      apply no_zero_extract in H13; auto.
      destruct H13 as [Hpos [Hforall [Hzero Hlast]]].
      exact Hforall. }
    { dump_pre_spatial.                                           (* Znth 0 <> 0 /\ Znth (n0-1) <> 0 *)
      apply no_zero_extract in H13; auto.
      destruct H13 as [Hpos [Hforall [Hzero Hlast]]].
      split; auto. }
Qed.