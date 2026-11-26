Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260723_19130313552_p096_count_up_to Require Import p096_count_up_to_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p096_count_up_to.
Local Open Scope sac.

(* Helper lemma: Znth i l d is in l when 0 <= i < Zlength l *)
Lemma Znth_In : forall {A: Type} (l: list A) (i: Z) (d: A),
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros. unfold Znth.
  apply nth_In.
  rewrite Zlength_correct in H.
  lia.
Qed.

(* Helper lemma: from count_up_to_state, all elements of result are >= 2 *)
Lemma count_up_to_state_elem_ge_2 : forall i result j,
  count_up_to_state i result ->
  0 <= j < Zlength result ->
  Znth j result 0 >= 2.
Proof.
  intros i result j Hstate Hrange.
  unfold count_up_to_state in Hstate.
  destruct Hstate as (Hi & Hlen & Hall_in & Hall_prime & Hsorted & Hnodup).
  pose proof (@Znth_In Z result j 0 Hrange) as Hin.
  apply Hall_in in Hin.
  destruct Hin as (Hlo & Hhi & Hprime).
  lia.
Qed.

(* Helper lemma: from count_up_to_state, i is bounded below by 2 *)
Lemma count_up_to_state_i_bound : forall i result,
  count_up_to_state i result ->
  2 <= i.
Proof.
  intros i result Hstate.
  unfold count_up_to_state in Hstate.
  destruct Hstate as (Hi & _).
  exact Hi.
Qed.

(* Wit 10: safety of division in inner loop condition *)
Lemma proof_of_p096_count_up_to_safety_wit_10 : p096_count_up_to_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. left.
    (* H1: count_up_to_state i result gives 2 <= i, so i <> INT_MIN *)
    apply count_up_to_state_i_bound in H1; lia.
  - dump_pre_spatial.
    assert (Znth (j - 0) result 0 >= 2) as Hnth_ge2.
    { replace (j - 0) with j by lia.
      apply count_up_to_state_elem_ge_2 with (i := i); [exact H1 |].
      rewrite <- H3; split; [exact H6 | exact H]. }
    lia.
Qed.

(* Wit 11: same as wit_10 with additional division condition *)
Lemma proof_of_p096_count_up_to_safety_wit_11 : p096_count_up_to_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. left.
    (* H2: count_up_to_state i result *)
    apply count_up_to_state_i_bound in H2; lia.
  - dump_pre_spatial.
    assert (Znth (j - 0) result 0 >= 2) as Hnth_ge2.
    { replace (j - 0) with j by lia.
      apply count_up_to_state_elem_ge_2 with (i := i); [exact H2 |].
      rewrite <- H4; split; [exact H7 | exact H0]. }
    lia.
Qed.