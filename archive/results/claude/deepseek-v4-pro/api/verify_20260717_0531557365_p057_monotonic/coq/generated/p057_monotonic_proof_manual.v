Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From SimpleC.EE.CAV.verify_20260717_0531557365_p057_monotonic Require Import p057_monotonic_goal.
Require Import p057_monotonic.
Local Open Scope Z_scope.

Import ListNotations.

(* Helper lemma: nondecreasing_57 extends from i to i+1 when the last pair is nondecreasing *)
Lemma nondecreasing_57_extend : forall (input : list Z) (i : Z),
  nondecreasing_57 input i ->
  (Znth (i - 1) input 0 <= Znth i input 0) ->
  nondecreasing_57 input (i + 1).
Proof.
  unfold nondecreasing_57.
  intros input i Hnd Hlast j Hj.
  assert (Hj_range : 1 <= j < i \/ j = i) by lia.
  destruct Hj_range as [Hj_lt | Hj_eq].
  - apply Hnd. lia.
  - subst j. exact Hlast.
Qed.

(* Helper lemma: nondecreasing_57 at i+1 implies it at i *)
Lemma nondecreasing_57_necessary : forall (input : list Z) (i : Z),
  nondecreasing_57 input (i + 1) ->
  nondecreasing_57 input i.
Proof.
  unfold nondecreasing_57.
  intros input i Hnd j Hj.
  apply Hnd. lia.
Qed.

(* Helper lemma: if not nondecreasing_57 at i, then not at i+1 either *)
Lemma nondecreasing_57_not_extend : forall (input : list Z) (i : Z),
  ~ nondecreasing_57 input i ->
  ~ nondecreasing_57 input (i + 1).
Proof.
  intros input i Hnot Hnext.
  apply Hnot. apply nondecreasing_57_necessary with (i := i). exact Hnext.
Qed.

(* Helper lemma: nonincreasing_57 extends from i to i+1 when the last pair is nonincreasing *)
Lemma nonincreasing_57_extend : forall (input : list Z) (i : Z),
  nonincreasing_57 input i ->
  (Znth i input 0 <= Znth (i - 1) input 0) ->
  nonincreasing_57 input (i + 1).
Proof.
  unfold nonincreasing_57.
  intros input i Hni Hlast j Hj.
  assert (Hj_range : 1 <= j < i \/ j = i) by lia.
  destruct Hj_range as [Hj_lt | Hj_eq].
  - apply Hni. lia.
  - subst j. exact Hlast.
Qed.

(* Helper lemma: nonincreasing_57 at i+1 implies it at i *)
Lemma nonincreasing_57_necessary : forall (input : list Z) (i : Z),
  nonincreasing_57 input (i + 1) ->
  nonincreasing_57 input i.
Proof.
  unfold nonincreasing_57.
  intros input i Hni j Hj.
  apply Hni. lia.
Qed.

(* Helper lemma: if not nonincreasing_57 at i, then not at i+1 either *)
Lemma nonincreasing_57_not_extend : forall (input : list Z) (i : Z),
  ~ nonincreasing_57 input i ->
  ~ nonincreasing_57 input (i + 1).
Proof.
  intros input i Hnot Hnext.
  apply Hnot. apply nonincreasing_57_necessary with (i := i). exact Hnext.
Qed.

(*
  Separation logic entailment helper:
  TT && emp |-- "P" && emp  reduces to  P
*)
Ltac solve_pure_entailment :=
  intros m H;
  destruct H as [HT Hem];
  unfold SeparationLogic.naive_C_Rules.andp;
  split; [| exact Hem];
  unfold SeparationLogic.naive_C_Rules.coq_prop.

(* proof_of_monotonic_entail_wit_1: loop invariant initialization *)
(* Prove TT && emp |-- "problem_57_prefix_z input 1 1 1" && emp *)
Lemma proof_of_monotonic_entail_wit_1 : monotonic_entail_wit_1.
Proof.
  unfold monotonic_entail_wit_1.
  right.
  intros l_size_pre input PreH1 PreH2 PreH3 PreH4.
  solve_pure_entailment.
  unfold problem_57_prefix_z.
  split.
  - left. split; [reflexivity | ].
    unfold nondecreasing_57. intros j Hj. lia.
  - left. split; [reflexivity | ].
    unfold nonincreasing_57. intros j Hj. lia.
Qed.

(* proof_of_monotonic_entail_wit_2_1: l[i] > l[i-1], decr = 0 *)
(* Prove TT && emp |-- "problem_57_prefix_z input (i+1) incr 0" && emp *)
Lemma proof_of_monotonic_entail_wit_2_1 : monotonic_entail_wit_2_1.
Proof.
  unfold monotonic_entail_wit_2_1.
  right.
  intros l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  solve_pure_entailment.
  unfold problem_57_prefix_z in *.
  destruct PreH8 as [[[Hincr_eq Hnd] | [Hincr_eq Hnot_nd]] Hdecr_case].
  - (* incr = 1, nondecreasing_57 input i *)
    split.
    + left. split; [exact Hincr_eq | ].
      apply nondecreasing_57_extend; [exact Hnd | lia].
    + right. split; [reflexivity | ].
      unfold nonincreasing_57.
      intros Hni.
      assert (Hni_at_i : Znth i input 0 <= Znth (i - 1) input 0).
      { apply Hni. lia. }
      lia.
  - (* incr = 0, ~ nondecreasing_57 input i *)
    split.
    + right. split; [exact Hincr_eq | ].
      apply nondecreasing_57_not_extend. exact Hnot_nd.
    + right. split; [reflexivity | ].
      unfold nonincreasing_57.
      intros Hni.
      assert (Hni_at_i : Znth i input 0 <= Znth (i - 1) input 0).
      { apply Hni. lia. }
      lia.
Qed.

(* proof_of_monotonic_entail_wit_2_2: l[i] < l[i-1], incr = 0 *)
(* Prove TT && emp |-- "problem_57_prefix_z input (i+1) 0 decr" && emp *)
Lemma proof_of_monotonic_entail_wit_2_2 : monotonic_entail_wit_2_2.
Proof.
  unfold monotonic_entail_wit_2_2.
  right.
  intros l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  solve_pure_entailment.
  unfold problem_57_prefix_z in *.
  destruct PreH8 as [Hincr_case [[Hdecr_eq Hni] | [Hdecr_eq Hnot_ni]]].
  - (* decr = 1, nonincreasing_57 input i *)
    split.
    + right. split; [reflexivity | ].
      unfold nondecreasing_57.
      intros Hnd.
      assert (Hnd_at_i : Znth (i - 1) input 0 <= Znth i input 0).
      { apply Hnd. lia. }
      lia.
    + left. split; [exact Hdecr_eq | ].
      apply nonincreasing_57_extend; [exact Hni | lia].
  - (* decr = 0, ~ nonincreasing_57 input i *)
    split.
    + right. split; [reflexivity | ].
      unfold nondecreasing_57.
      intros Hnd.
      assert (Hnd_at_i : Znth (i - 1) input 0 <= Znth i input 0).
      { apply Hnd. lia. }
      lia.
    + right. split; [exact Hdecr_eq | ].
      apply nonincreasing_57_not_extend. exact Hnot_ni.
Qed.

(* proof_of_monotonic_entail_wit_2_3: l[i] == l[i-1], both unchanged *)
(* Prove TT && emp |-- "problem_57_prefix_z input (i+1) incr decr" && emp *)
Lemma proof_of_monotonic_entail_wit_2_3 : monotonic_entail_wit_2_3.
Proof.
  unfold monotonic_entail_wit_2_3.
  right.
  intros l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  solve_pure_entailment.
  unfold problem_57_prefix_z in *.
  destruct PreH8 as [[[Hincr_eq Hnd] | [Hincr_eq Hnot_nd]] Hdecr_case].
  - (* incr = 1, nondecreasing_57 input i *)
    assert (Heq_nd : Znth (i - 1) input 0 <= Znth i input 0) by lia.
    assert (Heq_ni : Znth i input 0 <= Znth (i - 1) input 0) by lia.
    split.
    + left. split; [exact Hincr_eq | ].
      apply nondecreasing_57_extend; [exact Hnd | exact Heq_nd].
    + destruct Hdecr_case as [[Hdecr_eq Hni] | [Hdecr_eq Hnot_ni]].
      * left. split; [exact Hdecr_eq | ].
        apply nonincreasing_57_extend; [exact Hni | exact Heq_ni].
      * right. split; [exact Hdecr_eq | ].
        apply nonincreasing_57_not_extend. exact Hnot_ni.
  - (* incr = 0, ~ nondecreasing_57 input i *)
    assert (Heq_nd : Znth (i - 1) input 0 <= Znth i input 0) by lia.
    assert (Heq_ni : Znth i input 0 <= Znth (i - 1) input 0) by lia.
    split.
    + right. split; [exact Hincr_eq | ].
      apply nondecreasing_57_not_extend. exact Hnot_nd.
    + destruct Hdecr_case as [[Hdecr_eq Hni] | [Hdecr_eq Hnot_ni]].
      * left. split; [exact Hdecr_eq | ].
        apply nonincreasing_57_extend; [exact Hni | exact Heq_ni].
      * right. split; [exact Hdecr_eq | ].
        apply nonincreasing_57_not_extend. exact Hnot_ni.
Qed.

(* proof_of_monotonic_return_wit_1: incr != 1, decr != 1, i >= l_size *)
(* Prove TT && emp |-- "problem_57_spec_z input 0" && emp *)
Lemma proof_of_monotonic_return_wit_1 : monotonic_return_wit_1.
Proof.
  unfold monotonic_return_wit_1.
  right.
  intros l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  solve_pure_entailment.
  unfold problem_57_spec_z, problem_57_prefix_z in *.
  destruct PreH8 as [[[Hincr_eq Hnd] | [Hincr_eq Hnot_nd]] Hdecr_case].
  - (* incr = 1, but PreH2 says incr <> 1, contradiction *)
    exfalso. apply PreH2. exact Hincr_eq.
  - (* incr = 0, ~ nondecreasing_57 input i *)
    destruct Hdecr_case as [[Hdecr_eq Hni] | [Hdecr_eq Hnot_ni]].
    + (* decr = 1, but PreH1 says decr <> 1, contradiction *)
      exfalso. apply PreH1. exact Hdecr_eq.
    + (* decr = 0, ~ nonincreasing_57 input i *)
      assert (Hi_eq : i = l_size_pre) by lia.
      subst i.
      rewrite PreH5.
      right. split; [reflexivity | ].
      unfold not. intros [Hnd_all | Hni_all].
      * apply Hnot_nd. exact Hnd_all.
      * apply Hnot_ni. exact Hni_all.
Qed.

(* proof_of_monotonic_return_wit_2: incr = 1, i >= l_size *)
(* Prove TT && emp |-- "problem_57_spec_z input 1" && emp *)
Lemma proof_of_monotonic_return_wit_2 : monotonic_return_wit_2.
Proof.
  unfold monotonic_return_wit_2.
  right.
  intros l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  solve_pure_entailment.
  unfold problem_57_spec_z, problem_57_prefix_z in *.
  destruct PreH7 as [[[Hincr_eq Hnd] | [Hincr_eq Hnot_nd]] Hdecr_case].
  - (* incr = 1, nondecreasing_57 input i *)
    assert (Hi_eq : i = l_size_pre) by lia.
    subst i.
    rewrite PreH4.
    left. split; [reflexivity | ].
    left. exact Hnd.
  - (* incr = 0, but PreH1 says incr = 1, contradiction *)
    exfalso. rewrite Hincr_eq in PreH1. discriminate PreH1.
Qed.

(* proof_of_monotonic_return_wit_3: decr = 1, incr != 1, i >= l_size *)
(* Prove TT && emp |-- "problem_57_spec_z input 1" && emp *)
Lemma proof_of_monotonic_return_wit_3 : monotonic_return_wit_3.
Proof.
  unfold monotonic_return_wit_3.
  right.
  intros l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  solve_pure_entailment.
  unfold problem_57_spec_z, problem_57_prefix_z in *.
  destruct PreH8 as [[[Hincr_eq Hnd] | [Hincr_eq Hnot_nd]] Hdecr_case].
  - (* incr = 1, but PreH2 says incr <> 1, contradiction *)
    exfalso. apply PreH2. exact Hincr_eq.
  - (* incr = 0, ~ nondecreasing_57 input i *)
    destruct Hdecr_case as [[Hdecr_eq Hni] | [Hdecr_eq Hnot_ni]].
    + (* decr = 1, nonincreasing_57 input i *)
      assert (Hi_eq : i = l_size_pre) by lia.
      subst i.
      rewrite PreH5.
      left. split; [reflexivity | ].
      right. exact Hni.
    + (* decr = 0, but PreH1 says decr = 1, contradiction *)
      exfalso. rewrite Hdecr_eq in PreH1. discriminate PreH1.
Qed.