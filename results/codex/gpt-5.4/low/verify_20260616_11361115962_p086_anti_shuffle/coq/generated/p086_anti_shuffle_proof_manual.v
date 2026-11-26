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
From SimpleC.EE.CAV.verify_20260616_11361115962_p086_anti_shuffle Require Import p086_anti_shuffle_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p086_anti_shuffle.
Local Open Scope sac.

Lemma proof_of_p086_anti_shuffle_entail_wit_1 : p086_anti_shuffle_entail_wit_1.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  sep_apply CharArray.undef_full_to_undef_seg.
  unfold anti_out_prefix, anti_cur_prefix.
  simpl.
  subst retval.
  rewrite (CharArray.full_empty retval_2 0).
  rewrite (CharArray.full_empty retval_3 0).
  split_pure_spatial.
  - cancel (&( "n") # Int |-> len).
    cancel (CharArray.undef_seg retval_2 0 (len + 1)).
    cancel (CharArray.undef_seg retval_3 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hi_nat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  assert (Hi_z : Z.of_nat (Z.to_nat i) = i) by lia.
  unfold anti_out_prefix, anti_cur_prefix.
  rewrite Hi_nat.
  simpl.
  rewrite Hi_z.
  unfold anti_step_state.
  destruct (is_space (Znth i l 0)) eqn:Hspace.
  - apply Z.eqb_eq in Hspace.
    assert (Hi_len : 0 <= i < Zlength l) by lia.
    exfalso.
    apply H0.
    rewrite app_Znth1 by exact Hi_len.
    exact Hspace.
  - split_pure_spatial.
    assert (Hi_len : 0 <= i < Zlength l) by lia.
    rewrite app_Znth1 by exact Hi_len.
    simpl.
    replace
      (fst
         (let
          '(out_l, cur_l) := anti_state_nat (Z.to_nat i) l in
           (out_l, (cur_l ++ Znth i l 0 :: nil)%list)))
      with (fst (anti_state_nat (Z.to_nat i) l)) by reflexivity.
    replace
      (snd
         (let
          '(out_l, cur_l) := anti_state_nat (Z.to_nat i) l in
           (out_l, (cur_l ++ Znth i l 0 :: nil)%list)))
      with ((snd (anti_state_nat (Z.to_nat i) l)) ++ Znth i l 0 :: nil)%list
      by (destruct (anti_state_nat (Z.to_nat i) l); reflexivity).
    + cancel (CharArray.full out0 out_len (fst (anti_state_nat (Z.to_nat i) l))).
      cancel (CharArray.undef_seg out0 out_len cap).
      cancel (CharArray.undef_seg cur0 (cur_len + 1) cap).
      cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
      reflexivity.
    + split_pures.
      all: dump_pre_spatial; try lia.
      * exact H4.
      * exact H5.
      * exact H7.
      * exact H8.
      * rewrite H9. reflexivity.
      * rewrite H10. rewrite Zlength_app. simpl. lia.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p086_anti_shuffle_return_wit_1 : p086_anti_shuffle_return_wit_1.
Proof.
  pre_process.
Qed.
