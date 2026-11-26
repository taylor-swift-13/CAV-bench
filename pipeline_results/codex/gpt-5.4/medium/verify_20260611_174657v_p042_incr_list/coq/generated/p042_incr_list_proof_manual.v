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
From SimpleC.EE.CAV.verify_20260611_174657v_p042_incr_list Require Import p042_incr_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p042_incr_list_safety_wit_2 : p042_incr_list_safety_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i l_pre i l_size_pre l0 0).
  - dump_pre_spatial. lia.
  - prop_apply (valid_store_int (l_pre + i * sizeof(INT))).
    Intros.
    pose proof H5 i as Hi.
    assert (0 <= i /\ i < l_size_pre) by lia.
    specialize (Hi H8).
    destruct H7 as [[Hrange _] _].
    replace Int.min_signed with (-2147483648) in Hrange by reflexivity.
    entailer!.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  Exists (app prefix_2 (cons ((Znth i l0 0) + 1) nil)).
  entailer!.
  - intros k Hk.
    assert (k < i \/ k = i) by lia.
    destruct H7 as [Hlt | Heq].
    + rewrite app_Znth1 by (rewrite H4; lia).
      apply H6.
      lia.
    + subst k.
      rewrite app_Znth2 by (rewrite H4; lia).
      rewrite H4.
      replace (i - i) with 0 by lia.
      simpl.
      reflexivity.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  assert (i_2 = l_size_pre) by lia.
  subst i_2.
  rewrite H7.
  rewrite (IntArray.undef_seg_empty data l_size_pre).
  Exists prefix data.
  sep_apply_l_atomic (IntArray.seg_to_full data 0 l_size_pre prefix).
  entailer!.
  - replace (data + 0 * sizeof(INT)) with data by lia.
    replace (l_size_pre - 0) with l_size_pre by lia.
    cancel.
  - intros i Hi.
    rewrite <- H7 in Hi.
    apply H6.
    exact Hi.
Qed.
