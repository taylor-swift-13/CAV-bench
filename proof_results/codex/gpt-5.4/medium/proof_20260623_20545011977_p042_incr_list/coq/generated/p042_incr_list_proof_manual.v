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
From SimpleC.EE.CAV.proof_20260623_20545011977_p042_incr_list Require Import p042_incr_list_goal.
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
  assert (0 <= i < Zlength input_l) as Hi by lia.
  unfold list_incr_int_range in H5.
  pose proof (H5 i Hi) as Hrange.
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  unfold map_incr.
  simpl.
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre).
  - entailer!.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  replace (map_incr (sublist 0 (i + 1) input_l))
    with (map_incr (sublist 0 i input_l) ++ (Znth i input_l 0 + 1) :: nil).
  2: {
    unfold map_incr.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite map_app.
    simpl.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1)
      (map (fun x : Z => x + 1) (sublist 0 i input_l) ++
       (Znth i input_l 0 + 1) :: nil)).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.undef_seg data (i + 1) l_size_pre).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre).
  - entailer!.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  Exists (map_incr input_l) l_size_pre data_2.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  assert (HlenZ : Zlength input_l = l_size_pre) by lia.
  rewrite (sublist_self input_l l_size_pre) by exact (eq_sym HlenZ).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 l_size_pre (map_incr input_l)).
  replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
  replace (l_size_pre - 0) with l_size_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre).
    cancel (IntArray.full data_2 l_size_pre (map_incr input_l)).
  - assert (Hmaplen : Zlength (map_incr input_l) = l_size_pre).
    { rewrite H2. unfold map_incr. rewrite !Zlength_correct, length_map. reflexivity. }
    assert (Hspec : problem_42_spec input_l (map_incr input_l)).
    { split.
      - rewrite H2 in Hmaplen. exact (eq_sym Hmaplen).
      - intros idx Hidx.
        unfold map_incr.
        rewrite (Znth_indep (map (fun x : Z => x + 1) input_l) idx 0 1) by exact Hidx.
        unfold Znth.
        rewrite map_nth_len with (dy := 0).
        2: {
          apply Nat2Z.inj_lt.
          rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct.
          lia.
        }
        lia.
    }
    entailer!.
Qed.
