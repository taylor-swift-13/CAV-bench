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
From SimpleC.EE.CAV.proof_20260625_0030431392_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p100_make_a_pile.
Local Open Scope sac.

Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  apply H7; lia.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Proof.
  pre_process.
  entailer!.
  pose proof (H7 i) as Hrange.
  specialize (Hrange ltac:(lia)).
  lia.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  change (sublist 0 0 (make_pile n0)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n0).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
    cancel (((&("n"))) # Int |-> n0).
  - entailer!.
    unfold make_pile.
    rewrite Zlength_correct.
    rewrite length_map.
    rewrite Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  assert (Hitem : Znth i (make_pile n0) 0 = n0 + 2 * i).
  {
    unfold make_pile, Znth.
    rewrite (@nth_indep Z (map (fun i0 : Z => n0 + 2 * i0) (Zseq 0 (Z.to_nat n0)))
      (Z.to_nat i) 0%Z (n0 + 2 * 0%Z)).
    2: {
      rewrite length_map.
      rewrite Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    change
      (nth (Z.to_nat i) (map (fun i0 : Z => n0 + 2 * i0) (Zseq 0 (Z.to_nat n0)))
         ((fun i0 : Z => n0 + 2 * i0) 0%Z) = n0 + 2 * i).
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    lia.
  }
  split_pure_spatial.
  - rewrite (sublist_split 0 (i + 1) i (make_pile n0)) by lia.
    rewrite (sublist_single 0 i (make_pile n0)) by lia.
    rewrite Hitem.
    cancel (IntArray.seg data 0 (i + 1) (sublist 0 i (make_pile n0) ++ (n0 + 2 * i) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
Qed.

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0) by lia.
  subst i.
  Exists (make_pile n0) n0 data_2.
  assert (Hlen : Zlength (make_pile n0) = n0).
  {
    unfold make_pile.
    rewrite Zlength_correct.
    rewrite length_map.
    rewrite Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  rewrite (sublist_self (make_pile n0) n0) by exact (eq_sym Hlen).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n0 (make_pile n0)).
  replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
    cancel (IntArray.full data_2 n0 (make_pile n0)).
  - entailer!.
    unfold problem_100_spec.
    split; [lia |].
    split; [exact Hlen |].
    intros j Hj.
    unfold make_pile, Znth.
    rewrite (@nth_indep Z (map (fun i0 : Z => n0 + 2 * i0) (Zseq 0 (Z.to_nat n0)))
      (Z.to_nat j) 0%Z (n0 + 2 * 0%Z)).
    2: {
      rewrite length_map.
      rewrite Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    change
      (nth (Z.to_nat j) (map (fun i0 : Z => n0 + 2 * i0) (Zseq 0 (Z.to_nat n0)))
         ((fun i0 : Z => n0 + 2 * i0) 0%Z) = n0 + 2 * j).
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    lia.
Qed.
