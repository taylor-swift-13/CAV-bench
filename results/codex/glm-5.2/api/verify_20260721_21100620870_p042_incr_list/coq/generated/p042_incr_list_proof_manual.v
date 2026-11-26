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
From SimpleC.EE.CAV.verify_20260721_21100620870_p042_incr_list Require Import p042_incr_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p042_incr_list.
Local Open Scope sac.

Lemma Zlength_map_incr: forall (l: list Z),
  Zlength (map_incr l) = Zlength l.
Proof.
  intros l. unfold map_incr.
  rewrite !Zlength_correct.
  rewrite map_length.
  reflexivity.
Qed.

Lemma map_incr_Znth: forall (i: Z) (l: list Z),
  0 <= i < Zlength l ->
  Znth i (map_incr l) 0 = Znth i l 0 + 1.
Proof.
  intros i l Hr.
  unfold map_incr, Znth.
  assert (Hlen: (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hr; lia).
  assert (Hnth: nth (Z.to_nat i) (map (fun x => x + 1) l) 0
                = nth (Z.to_nat i) (map (fun x => x + 1) l) ((fun x : Z => x + 1) 0)).
  { apply nth_indep. rewrite map_length. exact Hlen. }
  rewrite Hnth.
  exact (map_nth (fun x : Z => x + 1) l 0 (Z.to_nat i)).
Qed.

Lemma problem_42_spec_map_incr: forall (input_l: list Z),
  problem_42_spec input_l (map_incr input_l).
Proof.
  intros input_l.
  unfold problem_42_spec.
  split.
  - symmetry. apply Zlength_map_incr.
  - intros j Hj.
    apply map_incr_Znth.
    rewrite Zlength_map_incr in Hj.
    exact Hj.
Qed.

Lemma proof_of_p042_incr_list_safety_wit_3 : p042_incr_list_safety_wit_3.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
  match goal with
  | H: list_incr_int_range input_l |- _ =>
    unfold list_incr_int_range in H;
    match goal with
    | Hi: 0 <= i, Hlt: i < l_size_pre, Hlen: l_size_pre = Zlength input_l |- _ =>
      assert (Hr: 0 <= i < Zlength input_l) by (rewrite <- Hlen; split; [exact Hi | exact Hlt]);
      specialize (H i Hr);
      destruct H as [Hlo Hhi];
      assumption
    end
  end.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  change (sublist 0 0 (map_incr input_l)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (&(retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&(retval # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  assert (Hlm: Zlength (map_incr input_l) = l_size_pre).
  { rewrite Zlength_map_incr.
    match goal with H: l_size_pre = Zlength input_l |- _ => symmetry; exact H end. }
  assert (Hr: 0 <= i < Zlength input_l).
  { match goal with Hi: 0 <= i, Hlt: i < l_size_pre, Hlen: l_size_pre = Zlength input_l |- _ =>
      rewrite <- Hlen; split; [exact Hi | exact Hlt] end. }
  replace (sublist 0 (i + 1) (map_incr input_l)) with
    (sublist 0 i (map_incr input_l) ++ (Znth i input_l 0 + 1) :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i (map_incr input_l)) by (try rewrite Hlm; lia).
    rewrite (sublist_single 0 i (map_incr input_l)) by (try rewrite Hlm; lia).
    rewrite (map_incr_Znth i input_l Hr).
    reflexivity.
  }
  split_pure_spatial.
  - cancel (&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&(out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.seg data 0 (i + 1) (sublist 0 i (map_incr input_l) ++ (Znth i input_l 0 + 1) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  Exists (map_incr input_l).
  Exists l_size_pre.
  Exists data_2.
  assert (Hlm: Zlength (map_incr input_l) = l_size_pre).
  { rewrite Zlength_map_incr.
    match goal with H: l_size_pre = Zlength input_l |- _ => symmetry; exact H end. }
  assert (Hspec: problem_42_spec input_l (map_incr input_l)) by apply problem_42_spec_map_incr.
  assert (Hi: i = l_size_pre) by lia.
  subst i.
  rewrite (sublist_self (map_incr input_l) l_size_pre) by (symmetry; exact Hlm).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 l_size_pre (map_incr input_l)).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (l_size_pre - 0) with l_size_pre by lia.
  split_pure_spatial.
  - cancel (&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&(out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full data_2 l_size_pre (map_incr input_l)).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; first [ lia | assumption | reflexivity | exact Hspec | exact (eq_sym Hlm) ].
Qed.
