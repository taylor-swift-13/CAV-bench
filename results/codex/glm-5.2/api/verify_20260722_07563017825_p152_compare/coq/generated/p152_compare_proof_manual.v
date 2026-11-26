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
From SimpleC.EE.CAV.verify_20260722_07563017825_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

(* ===== Helper Lemmas ===== *)

Lemma Zlength_sublist_0_local :
  forall (l : list Z) i,
    0 <= i <= Zlength l ->
    Zlength (sublist 0 i l) = i.
Proof.
  intros l i Hrange.
  rewrite Zlength_correct, sublist_length by lia.
  replace (i - 0) with i by lia.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma compare_list_app_local :
  forall l1 l2 a b,
    Zlength l1 = Zlength l2 ->
    compare_list (l1 ++ (a :: nil)) (l2 ++ (b :: nil)) =
      compare_list l1 l2 ++ (Z.abs (a - b) :: nil).
Proof.
  induction l1 as [|x l1']; intros l2 a b Hlen.
  - destruct l2 as [|y l2'].
    + simpl. reflexivity.
    + exfalso. change (Zlength (@nil Z)) with 0 in Hlen.
      rewrite Zlength_cons in Hlen.
      rewrite Zlength_correct in Hlen. lia.
  - destruct l2 as [|y l2'].
    + exfalso. rewrite Zlength_cons in Hlen.
      change (Zlength (@nil Z)) with 0 in Hlen.
      rewrite Zlength_correct in Hlen. lia.
    + simpl. f_equal. apply IHl1'.
      rewrite !Zlength_cons in Hlen. lia.
Qed.

Lemma compare_list_length_local :
  forall l1 l2,
    Zlength l1 = Zlength l2 ->
    Zlength (compare_list l1 l2) = Zlength l1.
Proof.
  induction l1 as [|x l1']; intros l2 Hlen.
  - destruct l2 as [|y l2'].
    + simpl. reflexivity.
    + exfalso. change (Zlength (@nil Z)) with 0 in Hlen.
      rewrite Zlength_cons in Hlen.
      rewrite Zlength_correct in Hlen. lia.
  - destruct l2 as [|y l2'].
    + exfalso. rewrite Zlength_cons in Hlen.
      change (Zlength (@nil Z)) with 0 in Hlen.
      rewrite Zlength_correct in Hlen. lia.
    + assert (Hcl : compare_list (x :: l1') (y :: l2') = Z.abs (x - y) :: compare_list l1' l2') by (simpl; reflexivity).
      rewrite Hcl.
      rewrite !Zlength_cons.
      assert (Hlen' : Zlength l1' = Zlength l2') by (rewrite !Zlength_cons in Hlen; lia).
      rewrite (IHl1' l2' Hlen').
      lia.
Qed.

Lemma compare_list_nth_local :
  forall l1 l2 i,
    Zlength l1 = Zlength l2 ->
    0 <= i < Zlength l1 ->
    Znth i (compare_list l1 l2) 0 = Z.abs (Znth i l1 0 - Znth i l2 0).
Proof.
  induction l1 as [|x l1']; intros l2 i Hlen Hrange.
  - destruct l2 as [|y l2'].
    + change (Zlength (@nil Z)) with 0 in Hrange. lia.
    + exfalso. change (Zlength (@nil Z)) with 0 in Hlen.
      rewrite Zlength_cons in Hlen.
      rewrite Zlength_correct in Hlen. lia.
  - destruct l2 as [|y l2'].
    + exfalso. rewrite Zlength_cons in Hlen.
      change (Zlength (@nil Z)) with 0 in Hlen.
      rewrite Zlength_correct in Hlen. lia.
    + rewrite !Zlength_cons in Hrange.
      rewrite !Zlength_cons in Hlen.
      assert (Hcl : compare_list (x :: l1') (y :: l2') = Z.abs (x - y) :: compare_list l1' l2') by (simpl; reflexivity).
      rewrite Hcl.
      destruct (Z.eq_dec i 0).
      * subst i. simpl. reflexivity.
      * assert (Hi : 0 < i) by lia.
        assert (Hi' : 0 <= i - 1 < Zlength l1') by lia.
        rewrite !Znth_cons by lia.
        rewrite (IHl1' l2' (i - 1)) by lia.
        reflexivity.
Qed.

Lemma compare_prefix_0_local :
  forall game guess, compare_prefix 0 game guess nil.
Proof.
  intros game guess.
  pose proof (Zlength_nonneg game) as Hg.
  pose proof (Zlength_nonneg guess) as Hgs.
  unfold compare_prefix, compare_prefix_list.
  repeat split; try lia; try (simpl; reflexivity).
Qed.

Lemma compare_prefix_step_local :
  forall i game guess output_prefix retval,
    compare_prefix i game guess output_prefix ->
    retval = Z.abs (Znth i game 0 - Znth i guess 0) ->
    0 <= i ->
    i + 1 <= Zlength game ->
    i + 1 <= Zlength guess ->
    compare_prefix (i + 1) game guess (output_prefix ++ (retval :: nil)).
Proof.
  intros i game guess output_prefix retval Hcp Hret Hge Hglen Hgslen.
  unfold compare_prefix, compare_prefix_list in *.
  destruct Hcp as [Hcp1 [Hcp2 Hcp3]].
  repeat split.
  - lia.
  - lia.
  - lia.
  - rewrite (sublist_split 0 (i + 1) i game) by lia.
    rewrite (sublist_split 0 (i + 1) i guess) by lia.
    rewrite (sublist_single 0 i game) by lia.
    rewrite (sublist_single 0 i guess) by lia.
    rewrite (compare_list_app_local (sublist 0 i game) (sublist 0 i guess) (Znth i game 0) (Znth i guess 0)).
    2: { rewrite !Zlength_sublist_0_local by lia. reflexivity. }
    rewrite <- Hcp3.
    rewrite <- Hret.
    reflexivity.
Qed.

Lemma compare_prefix_to_spec_local :
  forall n game guess output,
    compare_prefix n game guess output ->
    n = Zlength game ->
    n = Zlength guess ->
    problem_152_spec game guess output.
Proof.
  intros n game guess output Hcp Hng Hngs.
  unfold compare_prefix, compare_prefix_list in Hcp.
  destruct Hcp as [Hcp1 [Hcp2 Hcp3]].
  unfold problem_152_spec.
  assert (Hgg : Zlength game = Zlength guess) by lia.
  assert (Hsubg : sublist 0 n game = game) by (apply sublist_self; exact Hng).
  assert (Hsubgs : sublist 0 n guess = guess) by (apply sublist_self; exact Hngs).
  assert (Hcl : output = compare_list game guess).
  { rewrite Hsubg, Hsubgs in Hcp3. exact Hcp3. }
  repeat split.
  - exact Hgg.
  - rewrite Hcl. apply compare_list_length_local. exact Hgg.
  - intros i Hi. rewrite Hcl. apply compare_list_nth_local.
    + exact Hgg.
    + exact Hi.
Qed.

(* ===== Witness Proofs ===== *)

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Z.abs x_pre).
    symmetry. apply Z.abs_eq. lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Z.abs x_pre).
    symmetry. apply Z.abs_neq. lia.
Qed.

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  + dump_pre_spatial.
    assert (Hrange : 0 <= i < Zlength game_l) by (split; lia).
    match goal with H : compare_int_range _ _ |- _ => destruct (H i Hrange) as [Hgt Hle] end.
    exact Hle.
  + dump_pre_spatial.
    assert (Hrange : 0 <= i < Zlength game_l) by (split; lia).
    match goal with H : compare_int_range _ _ |- _ => destruct (H i Hrange) as [Hgt Hle] end.
    lia.
Qed.

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures.
  + dump_pre_spatial.
    assert (Hrange : 0 <= i < Zlength game_l) by (split; lia).
    match goal with H : compare_int_range _ _ |- _ => destruct (H i Hrange) as [Hgt Hle] end.
    exact Hle.
  + dump_pre_spatial.
    assert (Hrange : 0 <= i < Zlength game_l) by (split; lia).
    match goal with H : compare_int_range _ _ |- _ => destruct (H i Hrange) as [Hgt Hle] end.
    exact Hgt.
Qed.

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 guess_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [ assumption | lia | reflexivity | (simpl; reflexivity) | (apply compare_prefix_0_local) ].
Qed.

Lemma proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Proof.
  pre_process.
  Exists (app output_prefix_2 (retval :: nil)).
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      apply compare_prefix_step_local.
      * assumption.
      * assumption.
      * lia.
      * lia.
      * lia.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  pre_process.
  Exists output_prefix.
  Exists n.
  Exists data_2.
  assert (Hi : i = n) by lia.
  rewrite Hi in *.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n output_prefix).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (n - 0) with n by lia.
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      apply (compare_prefix_to_spec_local n).
      * assumption.
      * lia.
      * lia.
Qed.
