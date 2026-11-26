Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260703_18470832221_p042_incr_list Require Import p042_incr_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p042_incr_list.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p042_incr_list_safety_wit_3 : p042_incr_list_safety_wit_3.
Proof.
  pre_process.
  assert (Hrange : 0 <= i < Zlength input_l) by (rewrite <- H4; lia).
  specialize (H6 i Hrange).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    replace (sublist 0 0 (map_incr input_l)) with (@nil Z) by reflexivity.
    rewrite IntArray.seg_empty.
    sep_apply (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
    split_pure_spatial.
    + cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    + dump_pre_spatial. reflexivity.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  assert (Hmap_len : Zlength (map_incr input_l) = l_size_pre).
  {
    rewrite H4.
    unfold map_incr.
    repeat rewrite Zlength_correct.
    rewrite length_map.
    reflexivity.
  }
  assert (Hrange_map : 0 <= i < Zlength (map_incr input_l))
    by (rewrite Hmap_len; lia).
  assert (HZnth_map :
    Znth i (map_incr input_l) 0 = Znth i input_l 0 + 1).
  {
    rewrite (Znth_indep (map_incr input_l) i 0 1) by exact Hrange_map.
    unfold map_incr, Znth.
    change 1 with ((fun x : Z => x + 1) 0).
    rewrite map_nth.
    reflexivity.
  }
  assert (Hsingle :
    sublist i (i + 1) (map_incr input_l) =
    (Znth i input_l 0 + 1) :: nil).
  {
    rewrite (sublist_single 0 i (map_incr input_l))
      by exact Hrange_map.
    rewrite HZnth_map.
    reflexivity.
  }
  assert (Hprefix :
    sublist 0 (i + 1) (map_incr input_l) =
    sublist 0 i (map_incr input_l) ++ (Znth i input_l 0 + 1) :: nil).
  {
    assert (Hsplit_hi : i + 1 <= Zlength (map_incr input_l))
      by (rewrite Hmap_len; lia).
    rewrite (sublist_split 0 (i + 1) i (map_incr input_l))
      by lia.
    rewrite Hsingle.
    reflexivity.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 (i + 1)
      (sublist 0 i (map_incr input_l) ++ (Znth i input_l 0 + 1) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) l_size_pre).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_3 : p042_incr_list_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  assert (Hmap_len : Zlength (map_incr input_l) = l_size_pre).
  {
    rewrite H4.
    unfold map_incr.
    repeat rewrite Zlength_correct.
    rewrite length_map.
    reflexivity.
  }
  assert (Hprefix :
    sublist 0 l_size_pre (map_incr input_l) = map_incr input_l).
  {
    unfold sublist.
    simpl.
    replace (Z.to_nat l_size_pre) with (length (map_incr input_l)).
    2: {
      repeat rewrite Zlength_correct in Hmap_len.
      lia.
    }
    rewrite firstn_all.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply (IntArray.seg_to_full data 0 l_size_pre
      (sublist 0 l_size_pre (map_incr input_l))).
    rewrite Hprefix.
    rewrite IntArray.undef_seg_empty.
    replace (data + 0 * sizeof (INT)) with data by lia.
    replace (l_size_pre - 0) with l_size_pre by lia.
    cancel (IntArray.full data l_size_pre (map_incr input_l)).
    cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_42_spec.
      split.
      * rewrite <- H4.
        symmetry.
        exact Hmap_len.
      * intros j Hj.
        assert (Hrange_map_j : 0 <= j < Zlength (map_incr input_l))
          by (rewrite Hmap_len; lia).
        assert (HZnth_map :
          Znth j (map_incr input_l) 0 = Znth j input_l 0 + 1).
        {
          rewrite (Znth_indep (map_incr input_l) j 0 1) by exact Hrange_map_j.
          unfold map_incr, Znth.
          change 1 with ((fun x : Z => x + 1) 0).
          rewrite map_nth.
          reflexivity.
        }
        assert (Hsingle :
          sublist j (j + 1) (map_incr input_l) =
          (Znth j input_l 0 + 1) :: nil).
        {
          rewrite (sublist_single 0 j (map_incr input_l))
            by exact Hrange_map_j.
          rewrite HZnth_map.
          reflexivity.
        }
        rewrite (sublist_single 0 j (map_incr input_l)) in Hsingle
          by exact Hrange_map_j.
        inversion Hsingle.
        reflexivity.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  assert (Hmap_len : Zlength (map_incr input_l) = l_size_pre).
  {
    rewrite H2.
    unfold map_incr.
    repeat rewrite Zlength_correct.
    rewrite length_map.
    reflexivity.
  }
  Exists (map_incr input_l) l_size_pre data_2.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.full data_2 l_size_pre (map_incr input_l)).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. symmetry. exact Hmap_len.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H5.
Qed.
