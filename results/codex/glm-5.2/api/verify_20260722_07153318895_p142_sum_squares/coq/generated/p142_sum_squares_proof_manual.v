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
From SimpleC.EE.CAV.verify_20260722_07153318895_p142_sum_squares Require Import p142_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p142_sum_squares.
Local Open Scope sac.

(* ===== Helper lemmas ===== *)

Lemma tsf_cons : forall (x : Z) (xs : list Z) (start : Z),
  transformed_sum_from (x :: xs) start = transformed_value start x + transformed_sum_from xs (start + 1).
Proof. intros. reflexivity. Qed.

Lemma tsf_nil : forall (start : Z), transformed_sum_from nil start = 0.
Proof. intros. reflexivity. Qed.

Lemma transformed_sum_from_app : forall (l1 l2 : list Z) (start : Z),
  transformed_sum_from (l1 ++ l2) start =
  transformed_sum_from l1 start + transformed_sum_from l2 (start + Zlength l1).
Proof.
  induction l1; intros l2 start.
  - simpl. rewrite Zlength_nil, Z.add_0_r. reflexivity.
  - change ((a :: l1) ++ l2) with (a :: (l1 ++ l2)).
    rewrite tsf_cons, (tsf_cons a l1 start).
    rewrite IHl1, Zlength_cons.
    replace (Z.succ (Zlength l1)) with (Zlength l1 + 1) by lia.
    assert (Harg : start + 1 + Zlength l1 = start + (Zlength l1 + 1)) by lia.
    rewrite Harg.
    lia.
Qed.

Lemma transformed_prefix_sum_step : forall (i : Z) (l : list Z),
  0 <= i < Zlength l ->
  transformed_prefix_sum (i + 1) l = transformed_prefix_sum i l + transformed_value i (Znth i l 0).
Proof.
  intros i l Hrange.
  unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite transformed_sum_from_app.
  assert (Hcond : 0 <= 0 <= i /\ i <= Zlength l) by (split; lia).
  pose proof (Zlength_sublist 0 i l Hcond) as Hsub.
  rewrite Hsub.
  replace (0 + (i - 0)) with i by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite tsf_cons, tsf_nil.
  lia.
Qed.

Lemma sublist_zero_Zlength : forall (l : list Z),
  sublist 0 (Zlength l) l = l.
Proof.
  intros l.
  rewrite <- (app_nil_r l).
  rewrite Zlength_app, Zlength_nil, Z.add_0_r.
  rewrite sublist_app_exact1.
  rewrite app_nil_r. reflexivity.
Qed.

Lemma tv_rem3_zero : forall i x, Z.rem i 3 = 0 -> transformed_value i x = x * x.
Proof.
  intros i x H. unfold transformed_value.
  assert (Hb : Z.eqb (Z.rem i 3) 0 = true) by (apply Z.eqb_eq; exact H).
  rewrite Hb. reflexivity.
Qed.

Lemma tv_rem3_nz_rem4_zero : forall i x,
  Z.rem i 3 <> 0 -> Z.rem i 4 = 0 -> transformed_value i x = x * x * x.
Proof.
  intros i x H3 H4. unfold transformed_value.
  assert (Hb3 : Z.eqb (Z.rem i 3) 0 = false).
  { destruct (Z.eqb (Z.rem i 3) 0) eqn:E.
    - apply Z.eqb_eq in E. contradiction.
    - reflexivity. }
  rewrite Hb3.
  assert (Hb4 : Z.eqb (Z.rem i 4) 0 = true) by (apply Z.eqb_eq; exact H4).
  rewrite Hb4. reflexivity.
Qed.

Lemma tv_rem3_nz_rem4_nz : forall i x,
  Z.rem i 3 <> 0 -> Z.rem i 4 <> 0 -> transformed_value i x = x.
Proof.
  intros i x H3 H4. unfold transformed_value.
  assert (Hb3 : Z.eqb (Z.rem i 3) 0 = false).
  { destruct (Z.eqb (Z.rem i 3) 0) eqn:E.
    - apply Z.eqb_eq in E. contradiction.
    - reflexivity. }
  rewrite Hb3.
  assert (Hb4 : Z.eqb (Z.rem i 4) 0 = false).
  { destruct (Z.eqb (Z.rem i 4) 0) eqn:E.
    - apply Z.eqb_eq in E. contradiction.
    - reflexivity. }
  rewrite Hb4. reflexivity.
Qed.

(* ===== Safety witness tactics ===== *)

Ltac solve_safety_with_tf :=
  match goal with
  | H : sum_squares_int_range ?l |- _ =>
    destruct H as [HF HG];
    match goal with
    | Hsz : ?sz = Zlength ?l, Hilt : ?idx < ?sz, Hi : 0 <= ?idx |- _ =>
      assert (Hri : 0 <= idx < Zlength l) by (rewrite <- Hsz; lia);
      specialize (HF idx Hri); cbv beta in HF;
      destruct HF as [Hx2 [Hx3 Hbounds]];
      match goal with
      | Hr3 : Z.rem ?idx 3 = 0 |- _ =>
        assert (Htv : transformed_value idx (Znth idx l 0) = Znth idx l 0 * Znth idx l 0)
          by (apply tv_rem3_zero; exact Hr3);
        rewrite Htv in Hbounds
      | Hr3 : Z.rem ?idx 3 <> 0, Hr4 : Z.rem ?idx 4 = 0 |- _ =>
        assert (Htv : transformed_value idx (Znth idx l 0) = Znth idx l 0 * Znth idx l 0 * Znth idx l 0)
          by (apply tv_rem3_nz_rem4_zero; [exact Hr3 | exact Hr4]);
        rewrite Htv in Hbounds
      | Hr3 : Z.rem ?idx 3 <> 0, Hr4 : Z.rem ?idx 4 <> 0 |- _ =>
        assert (Htv : transformed_value idx (Znth idx l 0) = Znth idx l 0)
          by (apply tv_rem3_nz_rem4_nz; [exact Hr3 | exact Hr4]);
        rewrite Htv in Hbounds
      end;
      match goal with
      | Hs : ?s = transformed_prefix_sum ?idx2 ?l3 |- _ => rewrite <- Hs in Hbounds
      end;
      nia
    end
  end.

Ltac solve_safety_simple :=
  match goal with
  | H : sum_squares_int_range ?l |- _ =>
    destruct H as [HF HG];
    match goal with
    | Hsz : ?sz = Zlength ?l, Hilt : ?idx < ?sz, Hi : 0 <= ?idx |- _ =>
      assert (Hri : 0 <= idx < Zlength l) by (rewrite <- Hsz; lia);
      specialize (HF idx Hri); cbv beta in HF;
      destruct HF as [Hx2 [Hx3 Htf]];
      nia
    end
  end.

(* ===== Safety witnesses ===== *)

Lemma proof_of_p142_sum_squares_safety_wit_6 : p142_sum_squares_safety_wit_6.
Proof.
  pre_process. split_pures; dump_pre_spatial; solve_safety_with_tf.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process. split_pures; dump_pre_spatial; solve_safety_simple.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process. split_pures; dump_pre_spatial; solve_safety_with_tf.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process. split_pures; dump_pre_spatial; solve_safety_simple.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process. split_pures; dump_pre_spatial; solve_safety_simple.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process. split_pures; dump_pre_spatial; solve_safety_with_tf.
Qed.

(* ===== Entailment witnesses ===== *)

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      match goal with
      | Hsz : lst_size_pre = Zlength ?l, Hi : 0 <= i, Hilt : i < lst_size_pre |- _ =>
        assert (Hri : 0 <= i < Zlength l) by (rewrite <- Hsz; lia);
        rewrite (transformed_prefix_sum_step i l Hri)
      end;
      match goal with Hs : sum = _ |- _ => rewrite Hs end;
      match goal with Hr : Z.rem i 3 = 0 |- _ => rewrite (tv_rem3_zero i (Znth i input_l 0) Hr) end;
      lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      match goal with
      | Hsz : lst_size_pre = Zlength ?l, Hi : 0 <= i, Hilt : i < lst_size_pre |- _ =>
        assert (Hri : 0 <= i < Zlength l) by (rewrite <- Hsz; lia);
        rewrite (transformed_prefix_sum_step i l Hri)
      end;
      match goal with Hs : sum = _ |- _ => rewrite Hs end;
      match goal with
      | Hr3 : Z.rem i 3 <> 0, Hr4 : Z.rem i 4 = 0 |- _ =>
        rewrite (tv_rem3_nz_rem4_zero i (Znth i input_l 0) Hr3 Hr4)
      end;
      lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      match goal with
      | Hsz : lst_size_pre = Zlength ?l, Hi : 0 <= i, Hilt : i < lst_size_pre |- _ =>
        assert (Hri : 0 <= i < Zlength l) by (rewrite <- Hsz; lia);
        rewrite (transformed_prefix_sum_step i l Hri)
      end;
      match goal with Hs : sum = _ |- _ => rewrite Hs end;
      match goal with
      | Hr3 : Z.rem i 3 <> 0, Hr4 : Z.rem i 4 <> 0 |- _ =>
        rewrite (tv_rem3_nz_rem4_nz i (Znth i input_l 0) Hr3 Hr4)
      end;
      lia.
Qed.

(* ===== Return witness ===== *)

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; dump_pre_spatial.
    all: try assumption; try lia.
    all: assert (Hi : i = Zlength input_l) by lia.
    all: match goal with H : context[transformed_prefix_sum ?idx ?l] |- _ =>
           rewrite Hi in H;
           unfold transformed_prefix_sum in H;
           rewrite sublist_zero_Zlength in H;
           unfold problem_142_spec;
           rewrite H; reflexivity
         end.
Qed.
