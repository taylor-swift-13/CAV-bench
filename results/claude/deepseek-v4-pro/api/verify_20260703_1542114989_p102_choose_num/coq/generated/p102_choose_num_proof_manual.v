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
From SimpleC.EE.CAV.verify_20260703_1542114989_p102_choose_num Require Import p102_choose_num_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p102_choose_num.
Local Open Scope sac.

(* Helper lemma: for any y, Z.rem y 2 <> 1 implies Z.even y = true *)
Lemma rem_not1_even : forall y : Z,
  0 <= y -> Z.rem y 2 <> 1 -> Z.even y = true.
Proof.
  intros y Hnonneg Hrem.
  rewrite (Z.rem_mod_nonneg y 2 Hnonneg) in Hrem; try lia.
  pose proof (Zmod_even y) as Hm.
  rewrite Hm in Hrem.
  destruct (Z.even y) eqn:Heven.
  - reflexivity.
  - simpl in Hrem. exfalso. apply Hrem. reflexivity.
Qed.

(* return_wit_1: y%2 != 1, y = x, y >= x => problem_102_spec x y y *)
Lemma proof_of_p102_choose_num_return_wit_1 : p102_choose_num_return_wit_1.
Proof.
  pre_process.
  unfold problem_102_pre in *.
  repeat match goal with H: _ /\ _ |- _ => destruct H end.
  unfold problem_102_spec.
  entailer!.
  - (* Part 1: exists even -> y_pre is biggest even *)
    intros Hex.
    split.
    + (* Z.even y_pre = true *)
      apply rem_not1_even.
      * match goal with H: 1 <= y_pre |- _ => lia end.
      * simpl; match goal with H: not (@eq Z (Z.rem y_pre 2) 1) |- _ => exact H end.
    + split.
      * (* x_pre <= y_pre *)
        match goal with H: y_pre = x_pre |- _ => rewrite H; lia end.
      * split.
        -- (* y_pre <= y_pre *) lia.
        -- (* forall z', y_pre < z' <= y_pre -> Z.even z' = false *)
           intros z' Hrange. lia.
  - (* Part 2: no even -> y_pre = -1 *)
    intros Hnoeven.
    exfalso.
    apply Hnoeven.
    exists y_pre.
    split; [| split].
    + match goal with H: y_pre = x_pre |- _ => rewrite H; lia end.
    + lia.
    + apply rem_not1_even.
      * match goal with H: 1 <= y_pre |- _ => lia end.
      * simpl; match goal with H: not (@eq Z (Z.rem y_pre 2) 1) |- _ => exact H end.
Qed.

(* return_wit_2: y%2 != 1, y != x, y >= x => problem_102_spec x y y *)
Lemma proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Proof.
  pre_process.
  unfold problem_102_pre in *.
  repeat match goal with H: _ /\ _ |- _ => destruct H end.
  unfold problem_102_spec.
  entailer!.
  - (* Part 1: exists even -> y_pre is biggest even *)
    intros Hex.
    split.
    + (* Z.even y_pre = true *)
      apply rem_not1_even.
      * match goal with H: 1 <= y_pre |- _ => lia end.
      * simpl; match goal with H: not (@eq Z (Z.rem y_pre 2) 1) |- _ => exact H end.
    + split.
      * (* x_pre <= y_pre *) lia.
      * split.
        -- (* y_pre <= y_pre *) lia.
        -- (* forall z', y_pre < z' <= y_pre -> Z.even z' = false *)
           intros z' Hrange. lia.
  - (* Part 2: no even -> y_pre = -1 *)
    intros Hnoeven.
    exfalso.
    apply Hnoeven.
    exists y_pre.
    split; [| split].
    + lia.
    + lia.
    + apply rem_not1_even.
      * match goal with H: 1 <= y_pre |- _ => lia end.
      * simpl; match goal with H: not (@eq Z (Z.rem y_pre 2) 1) |- _ => exact H end.
Qed.

(* return_wit_3: y%2 = 1, y != x, y >= x => problem_102_spec x y (y-1) *)
Lemma proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Proof.
  pre_process.
  unfold problem_102_pre in *.
  repeat match goal with H: _ /\ _ |- _ => destruct H end.
  (* Rename hypotheses for clarity *)
  rename H into Hrem, H0 into Hneq, H1 into Hge.
  unfold problem_102_spec.
  entailer!.
  - (* Part 1: exists even -> y_pre-1 is biggest even *)
    intros Hex.
    split.
    + (* Z.even (y_pre - 1) = true *)
      rewrite Z.even_sub.
      compute.
      (* Goal: negb (Z.even y_pre) = true, i.e., Z.even y_pre = false *)
      assert (Heven_y : Z.even y_pre = false).
      { pose proof (Z.rem_mod_nonneg y_pre 2) as Hreq.
        assert (Hreq_inst : Z.rem y_pre 2 = y_pre mod 2) by (apply Hreq; lia).
        rewrite Hreq_inst in Hrem.
        rewrite Zmod_even in Hrem.
        destruct (Z.even y_pre) eqn:Heven; simpl in Hrem; try discriminate.
        reflexivity. }
      rewrite Heven_y. reflexivity.
    + split.
      * (* x_pre <= y_pre - 1 *)
        assert (Hy_gt_x : y_pre > x_pre) by lia.
        lia.
      * split.
        -- (* y_pre - 1 <= y_pre *) lia.
        -- (* forall z', y_pre-1 < z' <= y_pre -> Z.even z' = false *)
           intros z' Hrange.
           assert (Hz'_eq_y : z' = y_pre) by lia.
           subst z'.
           (* Prove Z.even y_pre = false, as above *)
           assert (Heven_y : Z.even y_pre = false).
           { pose proof (Z.rem_mod_nonneg y_pre 2) as Hreq.
             assert (Hreq_inst : Z.rem y_pre 2 = y_pre mod 2) by (apply Hreq; lia).
             rewrite Hreq_inst in Hrem.
             rewrite Zmod_even in Hrem.
             destruct (Z.even y_pre) eqn:Heven; simpl in Hrem; try discriminate.
             reflexivity. }
           rewrite Heven_y. reflexivity.
  - (* Part 2: no even -> y_pre-1 = -1 *)
    intros Hnoeven.
    exfalso.
    apply Hnoeven.
    exists (y_pre - 1).
    split; [| split].
    + assert (Hy_gt_x : y_pre > x_pre) by lia.
      lia.
    + lia.
    + rewrite Z.even_sub.
      compute.
      assert (Heven_y : Z.even y_pre = false).
      { pose proof (Z.rem_mod_nonneg y_pre 2) as Hreq.
        assert (Hreq_inst : Z.rem y_pre 2 = y_pre mod 2) by (apply Hreq; lia).
        rewrite Hreq_inst in Hrem.
        rewrite Zmod_even in Hrem.
        destruct (Z.even y_pre) eqn:Heven; simpl in Hrem; try discriminate.
        reflexivity. }
      rewrite Heven_y. reflexivity.
Qed.

(* return_wit_4: y%2 = 1, y = x, y >= x => problem_102_spec x y (-1) *)
Lemma proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Proof.
  pre_process.
  rename H into Hrem, H0 into Heq, H1 into Hge.
  rename H2 into Hx_pos, H7 into Hy_pos.
  rename H3 into Hx_low, H4 into Hx_high, H5 into Hy_low, H6 into Hy_high.
  unfold problem_102_pre in *.
  repeat match goal with H: _ /\ _ |- _ => destruct H end.
  unfold problem_102_spec.
  entailer!.
  - (* Part 1: exists even -> ... (vacuously true) *)
    intros Hex.
    destruct Hex as [z [Hz_x [Hz_y Hz_even]]].
    rewrite Heq in Hz_x, Hz_y.
    assert (Hz_eq_y : z = y_pre) by lia.
    subst z.
    (* Contradiction: Hz_even says Z.even y_pre = true, but Hrem says Z.rem y_pre 2 = 1 *)
    pose proof (Z.rem_mod_nonneg y_pre 2) as Hreq.
    assert (Hreq_inst : Z.rem y_pre 2 = y_pre mod 2) by (apply Hreq; lia).
    rewrite Hreq_inst in Hrem.
    rewrite Zmod_even in Hrem.
    rewrite Hz_even in Hrem.
    simpl in Hrem. discriminate Hrem.
  - (* Part 2: no even -> -1 = -1 *)
    intros Hnoeven.
    reflexivity.
Qed.

(* return_wit_5: y < x => problem_102_spec x y (-1) *)
Lemma proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.
Proof.
  pre_process.
  unfold problem_102_pre in *.
  repeat match goal with H: _ /\ _ |- _ => destruct H end.
  unfold problem_102_spec.
  entailer!.
  - (* Part 1: exists even -> ... (vacuously true) *)
    intros Hex.
    destruct Hex as [z [Hz_x [Hz_y Hz_even]]].
    lia.
  - (* Part 2: no even -> -1 = -1 *)
    intros Hnoeven.
    reflexivity.
Qed.

