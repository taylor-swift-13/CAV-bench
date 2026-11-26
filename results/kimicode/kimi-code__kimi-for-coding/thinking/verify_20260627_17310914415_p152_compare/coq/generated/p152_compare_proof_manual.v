Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260627_17310914415_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Z.abs x_pre). symmetry. apply Z.abs_eq. lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Z.abs x_pre). symmetry. apply Z.abs_neq. lia.
Qed.

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - specialize (H14 i ltac:(lia)). lia.
  - specialize (H14 i ltac:(lia)). lia.
Qed.

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  pre_process.
  sep_apply IntArray.undef_full_to_undef_seg.
  rewrite compare_prefix_list_0.
  rewrite IntArray.seg_empty.
  entailer!.
Qed.

Lemma proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Proof.
  pre_process.
  rewrite (compare_prefix_list_step i game_l guess_l) by lia.
  subst retval.
  entailer!.
Qed.

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq_n : i = n) by lia; subst i.
  assert (Hn_len : n = Zlength game_l) by lia.
  rewrite Hn_len.
  Exists (compare_prefix_list (Zlength game_l) game_l guess_l) (Zlength game_l) data_2.
  rewrite compare_prefix_list_full by lia.
  entailer!.
  all: try (sep_apply (IntArray.seg_to_full data_2 0 (Zlength game_l) (compare_list game_l guess_l));
            simpl;
            replace (data_2 + 0) with data_2 by lia;
            replace (Zlength game_l - 0) with (Zlength game_l) by lia;
            rewrite (IntArray.undef_seg_empty data_2 (Zlength game_l));
            entailer!).
  all: try (unfold problem_152_spec; repeat split; auto;
            [ rewrite (Zlength_compare_list game_l guess_l) by lia; auto
            | intros j Hj; rewrite compare_list_Znth by lia; reflexivity ]).
  all: try (rewrite (Zlength_compare_list game_l guess_l) by lia; auto).
Qed.

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - specialize (H14 i ltac:(lia)). lia.
  - specialize (H14 i ltac:(lia)). lia.
Qed.
