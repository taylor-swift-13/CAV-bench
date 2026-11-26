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
From SimpleC.EE.CAV.verify_20260613_13564510473_p042_incr_list Require Import p042_incr_list_goal.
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
    match goal with
    | Hrange : list_incr_int_range input_l |- _ =>
        unfold list_incr_int_range in Hrange;
        specialize (Hrange i);
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Hrange : list_incr_int_range input_l |- _ =>
        unfold list_incr_int_range in Hrange;
        specialize (Hrange i);
        lia
    end.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  change (sublist 0 0 (map_incr input_l)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  replace (sublist 0 (i + 1) (map_incr input_l))
    with (sublist 0 i (map_incr input_l) ++ (Znth i input_l 0 + 1) :: nil).
  2: {
    assert (Hmaplen : Zlength (map_incr input_l) = l_size_pre).
    {
      unfold map_incr.
      rewrite !Zlength_correct.
      rewrite map_length.
      rewrite H4.
      rewrite Zlength_correct.
      reflexivity.
    }
    rewrite (sublist_split 0 (i + 1) i (map_incr input_l)) by lia.
    rewrite (sublist_single 0 i (map_incr input_l)) by lia.
    assert (Hmapnth_general :
      forall l j, 0 <= j < Zlength l ->
        Znth j (map_incr l) 0 = Znth j l 0 + 1).
    {
      intros l j Hj.
      unfold map_incr.
      revert j Hj.
      induction l as [|x xs IH]; intros j Hj.
      - rewrite Zlength_nil in Hj. lia.
      - rewrite !Zlength_correct in Hj.
        simpl in Hj.
        simpl.
        destruct j as [|p|p].
        + rewrite !Znth0_cons.
          lia.
        + rewrite !Znth_cons by lia.
          assert (Hjp : 0 <= Z.pos p - 1 < Zlength xs).
          { rewrite Zlength_correct. lia. }
          apply (IH (Z.pos p - 1)).
          exact Hjp.
        + lia.
    }
    assert (Hmapnth : Znth i (map_incr input_l) 0 = Znth i input_l 0 + 1).
    {
      apply (Hmapnth_general input_l).
      rewrite <- H4.
      lia.
    }
    rewrite Hmapnth.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  Exists (map_incr input_l) l_size_pre data_2.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  assert (Hmaplen : Zlength (map_incr input_l) = l_size_pre).
  {
    unfold map_incr.
    rewrite !Zlength_correct.
    rewrite map_length.
    rewrite H4.
    rewrite Zlength_correct.
    reflexivity.
  }
  rewrite (sublist_self (map_incr input_l) l_size_pre) by exact (eq_sym Hmaplen).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 l_size_pre (map_incr input_l)).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (l_size_pre - 0) with l_size_pre by lia.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact (eq_sym Hmaplen).
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_42_spec.
      split.
      * rewrite !Zlength_correct.
        unfold map_incr.
        rewrite map_length.
        reflexivity.
      * intros j Hj.
        assert (Hmapnth_general :
          forall l k, 0 <= k < Zlength l ->
            Znth k (map_incr l) 0 = Znth k l 0 + 1).
        {
          intros l k Hk.
          unfold map_incr.
          revert k Hk.
          induction l as [|x xs IH]; intros k Hk.
          - rewrite Zlength_nil in Hk. lia.
          - rewrite !Zlength_correct in Hk.
            simpl in Hk.
            simpl.
            destruct k as [|p|p].
            + rewrite !Znth0_cons.
              lia.
            + rewrite !Znth_cons by lia.
              assert (Hkp : 0 <= Z.pos p - 1 < Zlength xs).
              { rewrite Zlength_correct. lia. }
              apply (IH (Z.pos p - 1)).
              exact Hkp.
            + lia.
        }
        apply (Hmapnth_general input_l).
        rewrite Hmaplen in Hj.
        rewrite H4 in Hj.
        exact Hj.
Qed.
