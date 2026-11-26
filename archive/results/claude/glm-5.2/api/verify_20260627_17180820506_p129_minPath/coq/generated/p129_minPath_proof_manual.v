Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260627_17180820506_p129_minPath Require Import p129_minPath_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.

Ltac c129_basic :=
  pre_process_default; try entailer!; try lia; try nia.

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof. c129_basic. Qed.

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  pre_process_default.
  unfold find_one_scan_state_129, no_one_before_129, scanned_before_129.
  entailer!.
  right.
  intros r c [[? ?] [? Hscan]].
  destruct Hscan as [? | [? ?]]; lia.
Qed.

Lemma proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Proof. aggressive_pre_process. try entailer!.
  try (match goal with
  | [ H : Zlength ?l = ?n |- context [Znth ?i ?l ?d1] ] =>
    match goal with
    | [ |- context [Znth ?i ?l ?d2] ] =>
      assert (0 <= i < Zlength l) by (rewrite H; lia);
      rewrite (Znth_indep l i d1 d2) by assumption
    end
  end).
  try entailer!.
  try (match goal with
  | [ H : Zlength ?l = ?n, H2 : forall r : Z, 0 <= r < ?n -> Zlength (Znth r ?l ?d) = ?n |- context [Zlength (Znth ?i ?l ?d2)] ] =>
    assert (0 <= i < Zlength l) by (rewrite H; lia);
    rewrite (Znth_indep l i d2 d) by assumption;
    apply H2; lia
  end).
Qed.

Lemma proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Proof.
  pre_process_default.
  Exists row_ptr_2.
  unfold find_one_scan_state_129, one_pos_z_129.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Proof.
  pre_process_default.
  Exists row_ptr_2.
  entailer!.
  apply find_one_scan_state_step_not_one_129; try lia; assumption.
Qed.

Lemma proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Proof.
  pre_process_default.
  match goal with
  | [ H : find_one_scan_state_129 ?rows ?n ?i ?j ?x ?y |- _ ] =>
    pose proof (find_one_scan_state_finish_row_129
      rows n i j x y ltac:(lia) ltac:(lia) ltac:(lia) H)
      as Hscan_next
  end.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i n_pre row_ptr rows
    (Znth i rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows __default__List_Z))
    (Znth i rows __default__List_Z)) with
    (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Proof.
  pre_process_default; try entailer!; try lia; try nia.
  assert (Hfound : find_one_state_129 rows n_pre n_pre 0 x y).
  { apply find_one_scan_state_found_129 with
      (row_default := __default__List_Z) (one_x := one_x) (one_y := one_y) (i := i).
  - assumption.
  - assumption.
  - lia.
  - lia.
  - assumption.
  - lia.
  - lia.
  - assumption. }
  assert (Hchk : checked_neighbor_min_129 rows n_pre x y 0 (n_pre * n_pre)) by
    (apply checked_neighbor_min_init_129; assumption).
  all: try assumption.
  unfold find_one_state_129, one_pos_z_129 in Hfound.
  destruct Hfound as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
  all: lia.
Qed.

Lemma proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Proof.
  pre_process_default.
  pose proof (find_one_scan_state_found_129
    rows n_pre i x y one_x one_y __default__List_Z
    PreH9 PreH11 ltac:(lia) ltac:(lia) PreH17
    ltac:(lia) ltac:(lia) PreH18) as Hfound.
  assert (i = n_pre) by lia; subst i.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_8_1 : minPath_entail_wit_8_1.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_8_2 : minPath_entail_wit_8_2.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_8_3 : minPath_entail_wit_8_3.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_9 : minPath_entail_wit_9.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_10_1 : minPath_entail_wit_10_1.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_10_2 : minPath_entail_wit_10_2.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_10_3 : minPath_entail_wit_10_3.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_11 : minPath_entail_wit_11.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_12_1 : minPath_entail_wit_12_1.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_12_2 : minPath_entail_wit_12_2.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_12_3 : minPath_entail_wit_12_3.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_13 : minPath_entail_wit_13.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_14_1 : minPath_entail_wit_14_1.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_14_2 : minPath_entail_wit_14_2.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_14_3 : minPath_entail_wit_14_3.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_15_1 : minPath_entail_wit_15_1.
Proof. c129_basic. Qed.
Lemma proof_of_minPath_entail_wit_15_2 : minPath_entail_wit_15_2.
Proof. c129_basic. Qed.

Lemma proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Proof.
  pre_process_default.
  assert (Ht_eq : t = k_pre) by lia.
  subst t.
  pose proof (min_neighbor_output_spec_129
    rows n_pre x y min k_pre output_l_2 ltac:(lia) PreH10 PreH9)
    as Hspec.
  Exists data_2 output_l_2 min.
  rewrite (IntArray.undef_seg_empty data_2 k_pre).
  sep_apply (IntArray.seg_to_full data_2 0 k_pre output_l_2).
  replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
  replace (k_pre - 0) with k_pre by lia.
  entailer!.
Qed.
