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
From SimpleC.EE.CAV.proof_20260625_23540131885_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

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
    pose proof (H12 i) as Hrange.
    specialize (Hrange ltac:(lia)).
    lia.
  - dump_pre_spatial.
    pose proof (H12 i) as Hrange.
    specialize (Hrange ltac:(lia)).
    lia.
Qed.

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 guess_size_pre).
  Exists (@nil Z).
  unfold compare_prefix, compare_prefix_list.
  change (sublist 0 0 game_l) with (@nil Z).
  change (sublist 0 0 guess_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  simpl.
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 guess_size_pre).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
  - entailer!.
Qed.

Lemma proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Proof.
  pre_process.
  Exists (output_l_2 ++ retval :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (output_l_2 ++ retval :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n).
  - split_pures; try (dump_pre_spatial; try assumption; try lia).
    + rewrite Zlength_app, Zlength_cons, Zlength_nil, H16.
      lia.
    + unfold compare_prefix in H17 |- *.
      destruct H17 as [Hrange [Hguess Heq]].
      repeat split; try lia.
      subst retval.
      rewrite Heq.
      unfold compare_prefix_list.
      assert (Happend :
        forall l1 l2 a b,
          length l1 = length l2 ->
          compare_list (l1 ++ a :: nil) (l2 ++ b :: nil) =
          compare_list l1 l2 ++ Z.abs (a - b) :: nil)
        by (intros l1; induction l1 as [|x xs IH]; intros l2 a b Hlen;
            [destruct l2 as [|y ys]; simpl in *; try discriminate; reflexivity
            |destruct l2 as [|y ys]; simpl in *; try discriminate;
             inversion Hlen; subst; simpl; rewrite IH by assumption; reflexivity]).
      assert (Hlen_sub :
        length (sublist 0 i game_l) = length (sublist 0 i guess_l))
        by (rewrite !sublist_length; lia).
      rewrite (sublist_split 0 (i + 1) i game_l) by lia.
      rewrite (sublist_split 0 (i + 1) i guess_l) by lia.
      rewrite (sublist_single 0 i game_l) by lia.
      rewrite (sublist_single 0 i guess_l) by lia.
      rewrite Happend by exact Hlen_sub.
      reflexivity.
Qed.

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n) by lia.
  subst i.
  Exists output_l_2.
  Exists n.
  Exists data_2.
  rewrite Hi.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n output_l_2).
  replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
  replace (n - 0) with n by lia.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel (IntArray.full data_2 n output_l_2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + assert (Hcompare_list_spec :
        forall g q,
          Zlength g = Zlength q ->
          problem_152_spec g q (compare_list g q)).
      {
        intros g; induction g as [|x xs IH]; intros q Hlen.
        - destruct q as [|y ys].
          + unfold problem_152_spec.
            simpl in *.
            split; [reflexivity |].
            split; [reflexivity |].
            intros j Hj.
            assert (False) by (rewrite Zlength_nil in Hj; lia).
            contradiction.
          + exfalso.
            rewrite Zlength_cons in Hlen.
            pose proof (Zlength_nonneg ys).
            assert (Hpos : (0 < Z.succ (Zlength ys))%Z) by lia.
            assert (Hzero : (Z.succ (Zlength ys) = 0)%Z) by (symmetry; exact Hlen).
            lia.
        - destruct q as [|y ys].
          + exfalso.
            rewrite Zlength_cons in Hlen.
            pose proof (Zlength_nonneg xs).
            assert (Hpos : (0 < Z.succ (Zlength xs))%Z) by lia.
            assert (Hzero : (Z.succ (Zlength xs) = 0)%Z) by exact Hlen.
            lia.
          + rewrite !Zlength_cons in Hlen.
            assert (Hlen_tail : Zlength xs = Zlength ys) by lia.
            specialize (IH ys Hlen_tail).
            destruct IH as [_ [Houtlen Hpointwise]].
            unfold problem_152_spec in *.
            simpl.
            split.
            { rewrite !Zlength_cons. exact Hlen. }
            split.
            { rewrite !Zlength_cons, Houtlen. reflexivity. }
            intros j Hj.
            destruct (Z.eq_dec j 0) as [-> | Hj0].
            * simpl. reflexivity.
            * rewrite !Znth_cons by lia.
              simpl.
              apply Hpointwise.
              assert (0 <= j - 1 < Zlength xs) by lia.
              lia.
      }
      unfold compare_prefix in H16.
      destruct H16 as [_ [_ Heq]].
      rewrite Heq.
      unfold compare_prefix_list.
      rewrite (sublist_self game_l n) by lia.
      rewrite (sublist_self guess_l n) by lia.
      apply Hcompare_list_spec.
      lia.
Qed.

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (H12 i) as Hrange.
    specialize (Hrange ltac:(lia)).
    lia.
  - dump_pre_spatial.
    pose proof (H12 i) as Hrange.
    specialize (Hrange ltac:(lia)).
    lia.
Qed.
