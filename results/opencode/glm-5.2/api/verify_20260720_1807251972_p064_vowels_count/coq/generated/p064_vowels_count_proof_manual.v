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
From SimpleC.EE.CAV.verify_20260720_1807251972_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

(* ===== Helper lemmas about count_regular_vowels_list ===== *)

Lemma count_regular_vowels_list_nonneg : forall l, 0 <= count_regular_vowels_list l.
Proof. induction l; simpl; try lia. destruct (is_regular_vowel a); lia. Qed.

Lemma count_regular_vowels_list_bounded : forall l, count_regular_vowels_list l <= Z.of_nat (length l).
Proof. induction l; simpl; try lia. destruct (is_regular_vowel a); lia. Qed.

Lemma count_regular_vowels_list_app : forall l1 l2,
  count_regular_vowels_list (l1 ++ l2) = count_regular_vowels_list l1 + count_regular_vowels_list l2.
Proof. intros l1 l2; induction l1; simpl; lia. Qed.

(* ===== Helper lemmas about count_regular_vowels_upto ===== *)

Lemma count_regular_vowels_upto_0 : forall l, count_regular_vowels_upto 0 l = 0.
Proof. intros. unfold count_regular_vowels_upto. simpl. reflexivity. Qed.

Lemma count_regular_vowels_upto_nonneg : forall i l, 0 <= i -> 0 <= count_regular_vowels_upto i l.
Proof. intros i l Hi. unfold count_regular_vowels_upto. apply count_regular_vowels_list_nonneg. Qed.

Lemma count_regular_vowels_upto_le : forall i l, 0 <= i -> i <= Zlength l ->
  count_regular_vowels_upto i l <= i.
Proof.
  intros i l Hi Hil. unfold count_regular_vowels_upto.
  pose proof (count_regular_vowels_list_bounded (firstn (Z.to_nat i) l)) as Hb.
  pose proof (Zlength_correct l) as Hzl.
  rewrite Hzl in Hil.
  rewrite length_firstn in Hb.
  assert (Hilt : (Z.to_nat i <= length l)%nat) by lia.
  rewrite Nat.min_l in Hb by exact Hilt.
  assert (Hzi : Z.of_nat (Z.to_nat i) = i) by lia.
  lia.
Qed.

Lemma count_regular_vowels_upto_bounds :
  forall i l n, 0 <= i -> i <= n -> Zlength l = n ->
  0 <= count_regular_vowels_upto i l /\ count_regular_vowels_upto i l <= n.
Proof.
  intros i l n Hi Hin Hzl.
  split.
  - apply count_regular_vowels_upto_nonneg; auto.
  - pose proof (count_regular_vowels_upto_le i l Hi).
    rewrite Hzl in H. lia.
Qed.

(* ===== Helper: firstn (S n) l = firstn n l ++ [nth n l d] ===== *)

Lemma firstn_S_cons : forall (n : nat) (l : list Z) (d : Z),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l d :: nil)%list.
Proof.
  induction n; intros l d H.
  - destruct l; [simpl in H; lia | simpl]. reflexivity.
  - destruct l; [simpl in H; lia | simpl]. f_equal. apply IHn. simpl in H. lia.
Qed.

(* ===== Helper: Znth i (l ++ [0]) 0 = Znth i l 0 when 0 <= i < Zlength l ===== *)

Lemma Znth_app_l0 : forall l i,
  0 <= i -> i < Zlength l ->
  Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros l i Hi Hlt. unfold Znth. apply app_nth1.
  pose proof (Zlength_correct l). lia.
Qed.

(* ===== Helper: count_regular_vowels_upto step lemma ===== *)

Lemma count_regular_vowels_upto_step :
  forall i l, 0 <= i -> i < Zlength l ->
  count_regular_vowels_upto (i + 1) l =
  count_regular_vowels_upto i l + (if is_regular_vowel (Znth i l 0) then 1 else 0).
Proof.
  intros i l Hi Hlt. unfold count_regular_vowels_upto.
  assert (Hsucc : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite Hsucc.
  pose proof (Zlength_correct l).
  assert (Hilt : (Z.to_nat i < length l)%nat) by lia.
  rewrite (firstn_S_cons (Z.to_nat i) l 0) by exact Hilt.
  rewrite count_regular_vowels_list_app.
  simpl.
  unfold Znth.
  lia.
Qed.

(* ===== Helper: count_regular_vowels_upto n l = count_regular_vowels_list l when Zlength l = n ===== *)

Lemma count_regular_vowels_upto_complete : forall l n,
  Zlength l = n -> 0 <= n -> count_regular_vowels_upto n l = count_regular_vowels_list l.
Proof.
  intros l n Hzl Hn. unfold count_regular_vowels_upto.
  pose proof (Zlength_correct l).
  assert (Hzn : Z.to_nat n = length l) by lia.
  rewrite Hzn. rewrite firstn_all. reflexivity.
Qed.

(* ===== Helper: is_regular_vowel false from inequalities ===== *)

Lemma is_regular_vowel_false : forall x,
  x <> 97 -> x <> 101 -> x <> 105 -> x <> 111 -> x <> 117 ->
  x <> 65 -> x <> 69 -> x <> 73 -> x <> 79 -> x <> 85 ->
  is_regular_vowel x = false.
Proof.
  intros x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
  unfold is_regular_vowel.
  rewrite (proj2 (Z.eqb_neq x 97) H1).
  rewrite (proj2 (Z.eqb_neq x 101) H2).
  rewrite (proj2 (Z.eqb_neq x 105) H3).
  rewrite (proj2 (Z.eqb_neq x 111) H4).
  rewrite (proj2 (Z.eqb_neq x 117) H5).
  rewrite (proj2 (Z.eqb_neq x 65) H6).
  rewrite (proj2 (Z.eqb_neq x 69) H7).
  rewrite (proj2 (Z.eqb_neq x 73) H8).
  rewrite (proj2 (Z.eqb_neq x 79) H9).
  rewrite (proj2 (Z.eqb_neq x 85) H10).
  reflexivity.
Qed.

(* ===== Helper: last_y_add ===== *)

Lemma last_y_add_121 : forall l n,
  Zlength l = n -> n > 0 -> Znth (n - 1) l 0 = 121 -> last_y_add l = 1.
Proof.
  intros l n Hzl Hpos Hz.
  unfold last_y_add. rewrite Hzl.
  destruct (Z.eqb n 0) eqn:E.
  - lia.
  - rewrite Hz. unfold is_y. reflexivity.
Qed.

Lemma last_y_add_89 : forall l n,
  Zlength l = n -> n > 0 -> Znth (n - 1) l 0 = 89 -> last_y_add l = 1.
Proof.
  intros l n Hzl Hpos Hz.
  unfold last_y_add. rewrite Hzl.
  destruct (Z.eqb n 0) eqn:E.
  - lia.
  - rewrite Hz. unfold is_y. reflexivity.
Qed.

Lemma last_y_add_0_nonneg : forall l n,
  Zlength l = n -> n <= 0 -> last_y_add l = 0.
Proof.
  intros l n Hzl Hle.
  pose proof (Zlength_correct l) as Hzc.
  unfold last_y_add. rewrite Hzl.
  destruct (Z.eqb n 0) eqn:E.
  - reflexivity.
  - apply Z.eqb_neq in E. lia.
Qed.

Lemma last_y_add_0_noty : forall l n,
  Zlength l = n -> n > 0 ->
  Znth (n - 1) l 0 <> 121 -> Znth (n - 1) l 0 <> 89 ->
  last_y_add l = 0.
Proof.
  intros l n Hzl Hpos Hne1 Hne2.
  unfold last_y_add. rewrite Hzl.
  destruct (Z.eqb n 0) eqn:E.
  - lia.
  - assert (is_y (Znth (n - 1) l 0) = false).
    { unfold is_y.
      rewrite (proj2 (Z.eqb_neq _ 121) Hne1).
      rewrite (proj2 (Z.eqb_neq _ 89) Hne2).
      reflexivity. }
    rewrite H. reflexivity.
Qed.

(* ===== Safety witnesses (count + 1 overflow) ===== *)

Lemma proof_of_p064_vowels_count_safety_wit_13 : p064_vowels_count_safety_wit_13.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_15 : p064_vowels_count_safety_wit_15.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_17 : p064_vowels_count_safety_wit_17.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_19 : p064_vowels_count_safety_wit_19.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_21 : p064_vowels_count_safety_wit_21.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_23 : p064_vowels_count_safety_wit_23.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_25 : p064_vowels_count_safety_wit_25.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_27 : p064_vowels_count_safety_wit_27.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_29 : p064_vowels_count_safety_wit_29.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_31 : p064_vowels_count_safety_wit_31.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_51 : p064_vowels_count_safety_wit_51.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_53 : p064_vowels_count_safety_wit_53.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : count = count_regular_vowels_upto ?i ?l,
      Hi : 0 <= ?i,
      Hilen : ?i <= ?len,
      Hzlen : Zlength ?l = ?len,
      Hlen : 0 <= ?len,
      Hlt : ?len < INT_MAX |- _ =>
      pose proof (count_regular_vowels_upto_bounds i l len Hi Hilen Hzlen) as [Hge Hle];
      lia
    end.
Qed.

(* ===== Entail witness 1: loop initialization ===== *)

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - solve [entailer!].
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. pose proof (count_regular_vowels_upto_0 l). lia.
    + dump_pre_spatial. exact H0.
Qed.


(* ===== Entail witnesses 2_1 through 2_10: loop preservation (vowel found) ===== *)

Ltac solve_entail_vowel :=
  pre_process;
  split_pure_spatial;
  [ solve [entailer!]
  | split_pures;
    [ dump_pre_spatial; lia
    | dump_pre_spatial; lia
    | dump_pre_spatial; assumption
    | dump_pre_spatial; assumption
    | dump_pre_spatial; assumption
    | dump_pre_spatial;
      match goal with
      | Hz : Znth ?i _ 0 = ?v, Hc : ?count = count_regular_vowels_upto ?i ?l,
        Hi : 0 <= ?i, Hilt : ?i < ?len, Hzl : Zlength ?l = ?len |- _ =>
        assert (Hlt : i < Zlength l) by (rewrite Hzl; exact Hilt);
        pose proof (Znth_app_l0 l i Hi Hlt) as Hz2;
        rewrite Hz2 in Hz;
        pose proof (count_regular_vowels_upto_step i l Hi Hlt) as Hstep;
        rewrite Hz in Hstep;
        unfold is_regular_vowel in Hstep;
        simpl in Hstep;
        lia
      end
    | dump_pre_spatial; assumption ] ].

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof. solve_entail_vowel. Qed.


(* ===== Entail witness 2_11: loop preservation (not a vowel) ===== *)

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process.
  split_pure_spatial.
  - solve [entailer!].
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hc : ?count = count_regular_vowels_upto ?i ?l,
        Hi : 0 <= ?i, Hilt : ?i < ?len, Hzl : Zlength ?l = ?len |- _ =>
        assert (Hlt : i < Zlength l) by (rewrite Hzl; exact Hilt);
        pose proof (Znth_app_l0 l i Hi Hlt) as Hz2;
        rewrite Hz2 in *;
        pose proof (count_regular_vowels_upto_step i l Hi Hlt) as Hstep;
        assert (Hrv : is_regular_vowel (Znth i l 0) = false) by
          (unfold is_regular_vowel;
           repeat (match goal with
           | H : Znth ?j ?ll 0 <> ?v |- context [Z.eqb (Znth ?j ?ll 0) ?v] =>
             rewrite (proj2 (Z.eqb_neq _ v) H)
           end);
           reflexivity);
        rewrite Hrv in Hstep; simpl in Hstep; lia
      end.
    + dump_pre_spatial. assumption.
Qed.

(* ===== Return witnesses ===== *)

Lemma return_wit_3_proof :
  forall (l : list Z) (n i count : Z),
    n <= 0 -> 0 <= n -> i >= n -> i <= n ->
    Zlength l = n -> count = count_regular_vowels_upto i l ->
    count = count_regular_vowels_list l + last_y_add l.
Proof.
  intros l n i count Hle Hge Hige Hile Hzl Hc.
  assert (Hn0 : n = 0) by lia. rewrite Hn0 in *. clear Hn0.
  assert (Hi0 : i = 0) by lia. rewrite Hi0 in *. clear Hi0.
  pose proof (count_regular_vowels_upto_0 l) as Hu0.
  rewrite Hu0 in Hc.
  pose proof (count_regular_vowels_upto_complete l 0 Hzl Hge) as Hcomp.
  rewrite Hcomp in Hu0.
  assert (Hlya : last_y_add l = 0) by (apply last_y_add_0_nonneg with (n := 0); [exact Hzl | lia]).
  lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - solve [entailer!].
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_64_spec.
      match goal with
      | Hz : Znth (?n - 1) _ 0 = 121,
        Hpos : ?n > 0, Hige : ?i >= ?n, Hile : ?i <= ?n,
        Hzl : Zlength ?l = ?n, Hlen : 0 <= ?n,
        Hc : ?count = count_regular_vowels_upto ?i ?l |- _ =>
        assert (Hge : 0 <= n - 1) by lia;
        assert (Hlt : n - 1 < Zlength l) by (rewrite Hzl; lia);
        pose proof (Znth_app_l0 l (n - 1) Hge Hlt) as Hz2;
        rewrite Hz2 in Hz;
        assert (Hi : i = n) by lia; subst i;
        pose proof (count_regular_vowels_upto_complete l n Hzl Hlen) as Hcomp;
        rewrite Hcomp in Hc;
        pose proof (last_y_add_121 l n Hzl Hpos Hz) as Hlya;
        lia
      end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - solve [entailer!].
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_64_spec.
      match goal with
      | Hz : Znth (?n - 1) _ 0 = 89,
        Hpos : ?n > 0, Hige : ?i >= ?n, Hile : ?i <= ?n,
        Hzl : Zlength ?l = ?n, Hlen : 0 <= ?n,
        Hc : ?count = count_regular_vowels_upto ?i ?l |- _ =>
        assert (Hge : 0 <= n - 1) by lia;
        assert (Hlt : n - 1 < Zlength l) by (rewrite Hzl; lia);
        pose proof (Znth_app_l0 l (n - 1) Hge Hlt) as Hz2;
        rewrite Hz2 in Hz;
        assert (Hi : i = n) by lia; subst i;
        pose proof (count_regular_vowels_upto_complete l n Hzl Hlen) as Hcomp;
        rewrite Hcomp in Hc;
        pose proof (last_y_add_89 l n Hzl Hpos Hz) as Hlya;
        lia
      end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - solve [entailer!].
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_64_spec.
      eapply return_wit_3_proof; eassumption.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - solve [entailer!].
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_64_spec.
      match goal with
      | Hz121 : Znth (?n - 1) _ 0 <> 121, Hz89 : Znth (?n - 1) _ 0 <> 89,
        Hpos : ?n > 0, Hige : ?i >= ?n, Hile : ?i <= ?n,
        Hzl : Zlength ?l = ?n, Hlen : 0 <= ?n,
        Hc : ?count = count_regular_vowels_upto ?i ?l |- _ =>
        assert (Hge : 0 <= n - 1) by lia;
        assert (Hlt : n - 1 < Zlength l) by (rewrite Hzl; lia);
        pose proof (Znth_app_l0 l (n - 1) Hge Hlt) as Hz2;
        rewrite Hz2 in Hz121; rewrite Hz2 in Hz89;
        assert (Hi : i = n) by lia; subst i;
        pose proof (count_regular_vowels_upto_complete l n Hzl Hlen) as Hcomp;
        rewrite Hcomp in Hc;
        pose proof (last_y_add_0_noty l n Hzl Hpos Hz121 Hz89) as Hlya;
        lia
      end.
Qed.
