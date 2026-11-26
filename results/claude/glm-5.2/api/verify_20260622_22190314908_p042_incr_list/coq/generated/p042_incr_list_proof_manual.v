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
From SimpleC.EE.CAV.verify_20260622_22190314908_p042_incr_list Require Import p042_incr_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p042_incr_list.
Local Open Scope sac.

(* Helper lemmas *)

Lemma Zlength_map_incr : forall l,
  Zlength (map_incr l) = Zlength l.
Proof.
  intros. unfold map_incr.
  rewrite Zlength_correct, length_map, Zlength_correct. reflexivity.
Qed.

Lemma map_incr_Znth : forall l j,
  0 <= j < Zlength l ->
  Znth j (map_incr l) 0 = Znth j l 0 + 1.
Proof.
  intros l j H.
  unfold Znth, map_incr.
  assert (Hnat : (Z.to_nat j < length l)%nat).
  { rewrite Zlength_correct in H.
    destruct H as [Hj0 Hj1].
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by exact Hj0.
    exact Hj1. }
  rewrite (map_nth_len _ _ _ _ _ 0 0 Hnat).
  reflexivity.
Qed.

Lemma map_incr_app : forall l1 l2,
  map_incr (l1 ++ l2) = map_incr l1 ++ map_incr l2.
Proof.
  intros. unfold map_incr. rewrite map_app. reflexivity.
Qed.

Lemma problem_42_spec_map_incr : forall input_l,
  problem_42_spec input_l (map_incr input_l).
Proof.
  intros. unfold problem_42_spec.
  split.
  - rewrite Zlength_map_incr. reflexivity.
  - intros j Hj.
    rewrite Zlength_map_incr in Hj.
    apply map_incr_Znth. exact Hj.
Qed.

(* Safety witness 3: overflow check for l[i] + 1 *)
Lemma proof_of_p042_incr_list_safety_wit_3 : p042_incr_list_safety_wit_3.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - assert (Hr : 0 <= i < Zlength input_l) by lia.
    specialize (H5 i Hr).
    destruct H5 as [Hlo Hhi].
    exact Hhi.
  - assert (Hr : 0 <= i < Zlength input_l) by lia.
    specialize (H5 i Hr).
    destruct H5 as [Hlo Hhi].
    exact Hlo.
Qed.

(* Loop entry: convert undef_full to undef_seg(0,n) + empty seg(0,0,nil) *)
Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  unfold map_incr. simpl.
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.undef_seg retval_2 0 l_size_pre).
  - split_pures; dump_pre_spatial; solve [lia | assumption | reflexivity].
Qed.

(* Loop step: show map_incr(sublist(0,i+1,input_l)) = map_incr(sublist(0,i,input_l)) ++ [Znth i input_l 0 + 1] *)
Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  replace (map_incr (sublist 0 (i + 1) input_l))
    with (map_incr (sublist 0 i input_l) ++ (Znth i input_l 0 + 1 :: nil)).
  2: {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_incr_app.
    unfold map_incr. simpl. reflexivity.
  }
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 (i + 1) (map_incr (sublist 0 i input_l) ++ (Znth i input_l 0 + 1 :: nil))).
    cancel (IntArray.undef_seg data (i + 1) l_size_pre).
  - split_pures; dump_pre_spatial; solve [lia | assumption | reflexivity].
Qed.

(* Loop exit: convert seg(0, l_size, map_incr(input_l)) to full(data, l_size, map_incr(input_l)) *)
Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_length l_pre).
  Intros_p Hlen.
  Exists (map_incr input_l) l_size_pre data_2.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  assert (HlenZ : Zlength input_l = l_size_pre) by lia.
  rewrite (sublist_self input_l l_size_pre) by exact (eq_sym HlenZ).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 l_size_pre (map_incr input_l)).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (l_size_pre - 0) with l_size_pre by lia.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.full data_2 l_size_pre (map_incr input_l)).
  - split_pures; dump_pre_spatial; solve [lia | assumption | reflexivity | apply problem_42_spec_map_incr | (rewrite Zlength_map_incr; assumption) | (rewrite Zlength_map_incr; lia)].
Qed.
