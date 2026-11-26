Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_11472616096_p042_incr_list Require Import p042_incr_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p042_incr_list.
Local Open Scope sac.

Lemma proof_of_p042_incr_list_safety_wit_2 : p042_incr_list_safety_wit_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold list_incr_int_range in H6.
    specialize (H6 i).
    lia.
  - dump_pre_spatial.
    unfold list_incr_int_range in H6.
    specialize (H6 i).
    lia.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  unfold map_incr.
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  replace (map_incr (sublist 0 (i + 1) input_l))
    with (map_incr (sublist 0 i input_l) ++ (Znth i input_l 0 + 1) :: nil).
  2: {
    unfold map_incr.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite map_app.
    rewrite (sublist_single 0 i input_l) by lia.
    simpl.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1)
      (map_incr (sublist 0 i input_l) ++ (Znth i input_l 0 + 1) :: nil)).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.undef_seg data (i + 1) l_size_pre).
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_length l_pre).
  Intros_p Hlen.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  assert (HlenZ : Zlength input_l = l_size_pre) by (pose proof (Zlength_correct input_l); lia).
  assert (HZmap : Zlength (map_incr input_l) = Zlength input_l).
  {
    unfold map_incr.
    repeat rewrite Zlength_correct.
    rewrite length_map.
    reflexivity.
  }
  rewrite (sublist_self input_l l_size_pre) by exact (eq_sym HlenZ).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 l_size_pre (map_incr input_l)).
  replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
  rewrite Z.sub_0_r.
  Exists (map_incr input_l) l_size_pre data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 l_size_pre (map_incr input_l)).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      rewrite HZmap.
      exact H4.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      unfold problem_42_spec.
      split.
      * rewrite HZmap.
        reflexivity.
      * intros j Hj.
        unfold map_incr.
        unfold Znth.
        rewrite (map_nth_len _ _ (fun x : Z => x + 1) input_l (Z.to_nat j) 0 0) by lia.
        reflexivity.
Qed.
