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
From SimpleC.EE.CAV.verify_20260623_21523431073_p042_incr_list Require Import p042_incr_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p042_incr_list.
Local Open Scope sac.

Lemma IntArray_seg_list_eq : forall x lo hi l1 l2,
  l1 = l2 -> IntArray.seg x lo hi l1 |-- IntArray.seg x lo hi l2.
Proof.
  intros. subst. cancel.
Qed.

Lemma proof_of_p042_incr_list_safety_wit_3 : p042_incr_list_safety_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  - dump_pre_spatial.
    unfold list_incr_int_range in H4.
    apply H4.
    split; [lia |].
    rewrite Hlen.
    lia.
  - dump_pre_spatial.
    unfold list_incr_int_range in H4.
    apply H4.
    split; [lia |].
    rewrite Hlen.
    lia.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  change (sublist 0 0 (map_incr input_l)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - assert (Hlist_eq : sublist 0 i (map_incr input_l) ++ Znth i input_l 0 + 1 :: nil =
                      sublist 0 (i + 1) (map_incr input_l)).
    {
      rewrite (sublist_split 0 (i + 1) i (map_incr input_l)) by lia.
      assert (Hrange : 0 <= i < Zlength (map_incr input_l)).
      {
        rewrite !Zlength_correct.
        rewrite map_length.
        rewrite <- Zlength_correct.
        rewrite Hlen.
        lia.
      }
      rewrite (sublist_single i (map_incr input_l) 0 Hrange).
      unfold map_incr, Znth.
      rewrite map_length.
      assert (Hlen_nat : (Z.to_nat i < length input_l)%nat).
      { rewrite <- Zlength_correct. lia. }
      rewrite (map_nth_len Z Z (fun x : Z => x + 1) input_l (Z.to_nat i) 0 0 Hlen_nat).
      reflexivity.
    }
    sep_apply (IntArray_seg_list_eq data 0 (i + 1) _ _ Hlist_eq).
    cancel (IntArray.seg data 0 (i + 1) (sublist 0 (i + 1) (map_incr input_l))).
    cancel (IntArray.undef_seg data (i + 1) l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  assert (HlenZ : Zlength (map_incr input_l) = l_size_pre).
  {
    unfold map_incr.
    rewrite !Zlength_correct.
    rewrite map_length.
    rewrite <- Zlength_correct.
    rewrite <- H7.
    reflexivity.
  }
  rewrite (sublist_self (map_incr input_l) l_size_pre) by exact (eq_sym HlenZ).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 l_size_pre (map_incr input_l)).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (l_size_pre - 0) with l_size_pre by lia.
  Exists (map_incr input_l) l_size_pre data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 l_size_pre (map_incr input_l)).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre).
  - split_pures; dump_pre_spatial.
    + lia.
    + rewrite <- H7.
      rewrite !Zlength_correct.
      rewrite map_length.
      rewrite <- Zlength_correct.
      reflexivity.
    + unfold map_incr.
      reflexivity.
    + unfold problem_42_spec.
      split.
      * rewrite <- H7.
        rewrite !Zlength_correct.
        rewrite map_length.
        rewrite <- Zlength_correct.
        reflexivity.
      * intros i0 Hi0.
        rewrite Zlength_map in Hi0.
        rewrite <- H7 in Hi0.
        assert (Hi0' : 0 <= i0 < Zlength input_l) by lia.
        rewrite Znth_map by exact Hi0'.
        reflexivity.
Qed.
