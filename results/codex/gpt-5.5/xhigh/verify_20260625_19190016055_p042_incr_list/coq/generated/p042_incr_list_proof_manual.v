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
From SimpleC.EE.CAV.verify_20260625_19190016055_p042_incr_list Require Import p042_incr_list_goal.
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
  match goal with
  | H : list_incr_int_range _ |- _ => specialize (H i)
  end.
  repeat split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  rewrite IntArray.seg_empty.
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; auto; try lia].
  cancel.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  assert (Hlen_map: forall l, Zlength (map_incr l) = Zlength l).
  {
    intros l.
    unfold map_incr.
    repeat rewrite Zlength_correct.
    rewrite length_map.
    reflexivity.
  }
  assert (Hzmap: forall l j,
             0 <= j < Zlength l ->
             Znth j (map_incr l) 0 = Znth j l 0 + 1).
  {
    intros l j Hj.
    unfold map_incr, Znth.
    rewrite (map_nth_len Z Z (fun x => x + 1) l (Z.to_nat j) 0 0).
    - reflexivity.
    - rewrite Zlength_correct in Hj.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia.
  }
  assert (Hprefix:
            sublist 0 (i + 1) (map_incr input_l) =
            sublist 0 i (map_incr input_l) ++
            (Znth i input_l 0 + 1 :: nil)).
  {
    rewrite (sublist_split 0 (i + 1) i (map_incr input_l)).
    - rewrite (sublist_single 0 i (map_incr input_l)).
      + rewrite Hzmap by lia.
        reflexivity.
      + rewrite Hlen_map; lia.
    - lia.
    - rewrite Hlen_map; lia.
  }
  rewrite <- Hprefix.
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; auto; try lia].
  cancel.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  assert (Hlen_map: forall l, Zlength (map_incr l) = Zlength l).
  {
    intros l.
    unfold map_incr.
    repeat rewrite Zlength_correct.
    rewrite length_map.
    reflexivity.
  }
  assert (Hzmap: forall l j,
             0 <= j < Zlength l ->
             Znth j (map_incr l) 0 = Znth j l 0 + 1).
  {
    intros l j Hj.
    unfold map_incr, Znth.
    rewrite (map_nth_len Z Z (fun x => x + 1) l (Z.to_nat j) 0 0).
    - reflexivity.
    - rewrite Zlength_correct in Hj.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia.
  }
  assert (Hi: i = l_size_pre) by lia.
  subst i.
  Exists (map_incr input_l) l_size_pre data_2.
  repeat (split_pure_spatial || split_pures);
    try solve [dump_pre_spatial; auto; try (rewrite Hlen_map; lia); try lia].
  - sep_apply_l_atomic
      (IntArray.seg_to_full data_2 0 l_size_pre
         (sublist 0 l_size_pre (map_incr input_l))).
    simpl.
    rewrite Z.add_0_r.
    rewrite Z.sub_0_r.
    rewrite IntArray.undef_seg_empty.
    rewrite sepcon_emp_equiv.
    rewrite sublist_self by (rewrite Hlen_map; lia).
    cancel.
  - unfold problem_42_spec.
    split.
    + rewrite Hlen_map. reflexivity.
    + intros j Hj.
      rewrite Hlen_map in Hj.
      rewrite Hzmap by lia.
      reflexivity.
Qed.
