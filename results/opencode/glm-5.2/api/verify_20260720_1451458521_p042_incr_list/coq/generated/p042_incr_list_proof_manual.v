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
From SimpleC.EE.CAV.verify_20260720_1451458521_p042_incr_list Require Import p042_incr_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p042_incr_list.
Local Open Scope sac.

Lemma proof_of_p042_incr_list_safety_wit_3 : p042_incr_list_safety_wit_3.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - assert (Hin : 0 <= i < Zlength input_l) by lia.
    assert (Hboth : INT_MIN <= Znth i input_l 0 + 1 <= INT_MAX).
    { apply H6. exact Hin. }
    destruct Hboth as [Hlo Hhi].
    exact Hhi.
  - assert (Hin : 0 <= i < Zlength input_l) by lia.
    assert (Hboth : INT_MIN <= Znth i input_l 0 + 1 <= INT_MAX).
    { apply H6. exact Hin. }
    destruct Hboth as [Hlo Hhi].
    exact Hlo.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (&(retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&(retval # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial;
    try lia; try (simpl; reflexivity); try assumption.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  Exists (app data_prefix_2 (cons (Znth i input_l 0 + 1) nil)).
  split_pure_spatial.
  - cancel (&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&(out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.seg data 0 (i + 1) (app data_prefix_2 (cons (Znth i input_l 0 + 1) nil))).
    cancel (IntArray.undef_seg data (i + 1) l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + assumption.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + rewrite H10.
      replace (sublist 0 (i + 1) input_l) with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      2: { rewrite (sublist_split 0 (i + 1) i input_l) by lia.
           rewrite (sublist_single 0 i input_l) by lia.
           reflexivity. }
      unfold map_incr.
      rewrite map_app.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  Exists data_prefix.
  Exists l_size_pre.
  Exists data_2.
  assert (Hi : i = l_size_pre) by lia.
  rewrite Hi in *.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 l_size_pre data_prefix).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (l_size_pre - 0) with l_size_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full data_2 l_size_pre data_prefix).
    cancel (&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&(out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial;
    try lia.
    + rewrite H10.
      f_equal.
      apply sublist_self.
      pose proof (Zlength_correct input_l) as Hlen. lia.
    + rewrite H10.
      rewrite (sublist_self input_l l_size_pre).
      2: { pose proof (Zlength_correct input_l) as Hlen. lia. }
      unfold problem_42_spec, map_incr.
      split.
      * pose proof (length_map (fun z : Z => z + 1) input_l) as Hlm.
        pose proof (Zlength_correct (map (fun z : Z => z + 1) input_l)) as HlmZ.
        pose proof (Zlength_correct input_l) as HlZ.
        lia.
      * intros j Hj.
        assert (Hlen_eq : Zlength (map (fun z : Z => z + 1) input_l) = Zlength input_l).
        { pose proof (length_map (fun z : Z => z + 1) input_l) as Hlm.
          pose proof (Zlength_correct (map (fun z : Z => z + 1) input_l)) as HlmZ.
          pose proof (Zlength_correct input_l) as HlZ.
          lia. }
        rewrite Hlen_eq in Hj.
        assert (Hin_map : 0 <= j < Zlength (map (fun z : Z => z + 1) input_l)).
        { rewrite Hlen_eq. exact Hj. }
        rewrite (Znth_indep (map (fun z : Z => z + 1) input_l) j 0 1 Hin_map).
        unfold Znth.
        change (nth (Z.to_nat j) (map (fun z : Z => z + 1) input_l) ((fun z : Z => z + 1) 0)
               = (fun z : Z => z + 1) (nth (Z.to_nat j) input_l 0)).
        apply map_nth.
Qed.
