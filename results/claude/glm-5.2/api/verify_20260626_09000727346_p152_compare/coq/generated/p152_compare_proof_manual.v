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
From SimpleC.EE.CAV.verify_20260626_09000727346_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

(* Helper lemmas about compare_list and compare_prefix_list *)

Lemma compare_list_app_single :
  forall (l1 l2: list Z) (xa xb: Z),
    Zlength l1 = Zlength l2 ->
    compare_list (l1 ++ (xa :: nil)) (l2 ++ (xb :: nil)) =
    compare_list l1 l2 ++ (Z.abs (xa - xb) :: nil).
Proof.
  induction l1 as [|z l1 IHl1]; intros l2 xa xb Hlen.
  - destruct l2 as [|y ys].
    + simpl. reflexivity.
    + rewrite Zlength_nil in Hlen. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg ys). lia.
  - destruct l2 as [|y ys].
    + rewrite Zlength_nil in Hlen. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg l1). lia.
    + simpl. rewrite !Zlength_cons in Hlen. simpl in Hlen.
      assert (Hlen' : Zlength l1 = Zlength ys) by lia.
      rewrite (IHl1 ys xa xb Hlen'). reflexivity.
Qed.

Lemma compare_prefix_list_step :
  forall (i: Z) (game guess: list Z),
    0 <= i < Zlength game ->
    i < Zlength guess ->
    compare_prefix_list (i + 1) game guess =
    compare_prefix_list i game guess ++ (Z.abs (Znth i game 0 - Znth i guess 0) :: nil).
Proof.
  intros i game guess Hi Hj.
  unfold compare_prefix_list.
  rewrite (sublist_split 0 (i + 1) i game) by lia.
  rewrite (sublist_split 0 (i + 1) i guess) by lia.
  rewrite (sublist_single 0 i game) by lia.
  rewrite (sublist_single 0 i guess) by lia.
  apply compare_list_app_single.
  assert (H1 : Zlength (sublist 0 i game) = i) by (apply Zlength_sublist0; split; lia).
  assert (H2 : Zlength (sublist 0 i guess) = i) by (apply Zlength_sublist0; split; lia).
  lia.
Qed.

Lemma compare_list_length :
  forall (game guess: list Z),
    Zlength game = Zlength guess ->
    Zlength (compare_list game guess) = Zlength game.
Proof.
  induction game as [|x game IHgame]; intros guess Hlen.
  - destruct guess as [|y ys].
    + simpl. reflexivity.
    + rewrite Zlength_nil in Hlen. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg ys). lia.
  - destruct guess as [|y ys].
    + rewrite Zlength_nil in Hlen. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg game). lia.
    + replace (compare_list (x :: game) (y :: ys)) with (Z.abs (x - y) :: compare_list game ys) by reflexivity.
      rewrite !Zlength_cons. rewrite !Zlength_cons in Hlen.
      assert (Hlen' : Zlength game = Zlength ys) by lia.
      rewrite (IHgame ys Hlen'). reflexivity.
Qed.

Lemma compare_list_Znth :
  forall (game guess: list Z) (j: Z),
    0 <= j < Zlength game ->
    Zlength game = Zlength guess ->
    Znth j (compare_list game guess) 0 = Z.abs (Znth j game 0 - Znth j guess 0).
Proof.
  induction game as [|x game IHgame]; intros guess j Hj Hlen.
  - rewrite Zlength_nil in Hj. lia.
  - destruct guess as [|y ys].
    + rewrite Zlength_nil in Hlen. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg game). lia.
    + replace (compare_list (x :: game) (y :: ys)) with (Z.abs (x - y) :: compare_list game ys) by reflexivity.
      rewrite !Zlength_cons in Hlen.
      assert (Hlen' : Zlength game = Zlength ys) by lia.
      destruct (Z.eq_dec j 0) as [Hj0 | Hj0].
      * subst j. simpl. reflexivity.
      * assert (Hjpos : j > 0) by lia.
        rewrite Zlength_cons in Hj.
        assert (Hj1 : 0 <= j - 1 < Zlength game) by lia.
        rewrite (Znth_cons 0 j (Z.abs (x - y)) (compare_list game ys) Hjpos).
        rewrite (Znth_cons 0 j x game Hjpos).
        rewrite (Znth_cons 0 j y ys Hjpos).
        apply (IHgame ys (j - 1) Hj1 Hlen').
Qed.

Lemma compare_prefix_list_full :
  forall (game guess: list Z),
    Zlength game = Zlength guess ->
    compare_prefix_list (Zlength game) game guess = compare_list game guess.
Proof.
  intros game guess Hlen.
  unfold compare_prefix_list.
  rewrite (sublist_self game (Zlength game)) by reflexivity.
  rewrite (sublist_self guess (Zlength game)) by exact Hlen.
  reflexivity.
Qed.

(* Witness proofs *)

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hirange : 0 <= i < Zlength game_l) by lia.
    match goal with H : compare_int_range _ _ |- _ => specialize (H i Hirange) end.
    destruct H as [Hlo Hhi]. lia.
  - dump_pre_spatial.
    assert (Hirange : 0 <= i < Zlength game_l) by lia.
    match goal with H : compare_int_range _ _ |- _ => specialize (H i Hirange) end.
    destruct H as [Hlo Hhi]. lia.
Qed.

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 guess_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial;
    first [ lia | assumption | reflexivity |
            (unfold compare_prefix, compare_prefix_list, compare_list, sublist;
             simpl; repeat split; try lia; try reflexivity) ].
Qed.

Lemma proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Proof.
  pre_process.
  Exists (app prefix_l_2 (cons retval nil)).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial;
    try lia; try assumption; try reflexivity;
    try (unfold compare_prefix; repeat split; try lia;
         match goal with H : compare_prefix _ _ _ prefix_l_2 |- _ =>
           destruct H as [Hrange [Hj Hpfx]]
         end;
         rewrite Hpfx; symmetry;
         assert (Hstep : compare_prefix_list (i + 1) game_l guess_l =
                       compare_prefix_list i game_l guess_l
                       ++ (Z.abs (Znth i game_l 0 - Znth i guess_l 0) :: nil))
           by (apply compare_prefix_list_step; lia);
         rewrite Hstep;
         match goal with H : retval = Zabs _ |- _ => rewrite H end;
         reflexivity).
Qed.

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  pre_process.
  Exists prefix_l n data_2.
  assert (Hi : i = n) by lia.
  subst i.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n prefix_l).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (n - 0) with n by lia.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with H : compare_prefix _ _ _ prefix_l |- _ =>
        destruct H as [Hrange [Hj Hpfx]]
      end.
      assert (Hnlen : n = Zlength game_l) by lia.
      assert (Hpfx2 : prefix_l = compare_list game_l guess_l).
      { rewrite Hpfx. rewrite Hnlen.
        apply compare_prefix_list_full.
        match goal with H : problem_152_pre _ _ |- _ => exact H end. }
      rewrite Hpfx2.
      assert (Hclen : Zlength (compare_list game_l guess_l) = Zlength game_l).
      { apply compare_list_length.
        match goal with H : problem_152_pre _ _ |- _ => exact H end. }
      rewrite Hclen. lia.
    + dump_pre_spatial.
      unfold problem_152_spec. repeat split.
      * match goal with H : problem_152_pre _ _ |- _ => exact H end.
      * match goal with H : compare_prefix _ _ _ prefix_l |- _ =>
          destruct H as [Hrange [Hj Hpfx]]
        end.
        assert (Hnlen : n = Zlength game_l) by lia.
        assert (Hpfx2 : prefix_l = compare_list game_l guess_l).
        { rewrite Hpfx. rewrite Hnlen.
          apply compare_prefix_list_full.
          match goal with H : problem_152_pre _ _ |- _ => exact H end. }
        rewrite Hpfx2.
        assert (Hclen : Zlength (compare_list game_l guess_l) = Zlength game_l).
        { apply compare_list_length.
          match goal with H : problem_152_pre _ _ |- _ => exact H end. }
        rewrite Hclen. lia.
      * intros j Hj.
        match goal with H : compare_prefix _ _ _ prefix_l |- _ =>
          destruct H as [Hrange [Hpfx_j Hpfx]]
        end.
        assert (Hnlen : n = Zlength game_l) by lia.
        assert (Hpfx2 : prefix_l = compare_list game_l guess_l).
        { rewrite Hpfx. rewrite Hnlen.
          apply compare_prefix_list_full.
          match goal with H : problem_152_pre _ _ |- _ => exact H end. }
        rewrite Hpfx2.
        apply compare_list_Znth.
        -- exact Hj.
        -- match goal with H : problem_152_pre _ _ |- _ => exact H end.
Qed.

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hirange : 0 <= i < Zlength game_l) by lia.
    match goal with H : compare_int_range _ _ |- _ => specialize (H i Hirange) end.
    destruct H as [Hlo Hhi]. lia.
  - dump_pre_spatial.
    assert (Hirange : 0 <= i < Zlength game_l) by lia.
    match goal with H : compare_int_range _ _ |- _ => specialize (H i Hirange) end.
    destruct H as [Hlo Hhi]. lia.
Qed.

