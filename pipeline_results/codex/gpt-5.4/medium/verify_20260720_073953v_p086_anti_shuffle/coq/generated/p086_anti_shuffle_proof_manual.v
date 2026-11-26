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
From SimpleC.EE.CAV.verify_20260720_073953v_p086_anti_shuffle Require Import p086_anti_shuffle_goal.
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
  left.
  Exists in_l nil nil nil.
  entailer!.
  - apply anti_shuffle_nil.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Proof.
  pre_process.
  right.
  Exists rest_2 (cur_l_2 ++ Znth i (app in_l (cons 0 nil)) 0 :: nil) out_l_2 done_in_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (in_n + 1) (app in_l (cons 0 nil))).
    cancel (CharArray.full out out_len out_l_2).
    cancel (CharArray.undef_seg out out_len cap).
    cancel (CharArray.full cur (cur_len + 1) (cur_l_2 ++ Znth i (app in_l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg cur (cur_len + 1) cap).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial.
      rewrite Zlength_app. simpl. lia.
    + dump_pre_spatial.
      rewrite app_assoc. reflexivity.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      intros k Hk.
      rewrite app_Znth1 by (rewrite H10; lia).
      destruct (Z_lt_ge_dec k cur_len).
      * apply H13. lia.
      * assert (k = cur_len) by lia. subst k.
        rewrite app_Znth2 by (rewrite H10; lia).
        replace (cur_len - Zlength cur_l_2) with 0 by (rewrite H10; lia).
        simpl. exact H0.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p086_anti_shuffle_entail_wit_2_3 : p086_anti_shuffle_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p086_anti_shuffle_entail_wit_2_4 : p086_anti_shuffle_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p086_anti_shuffle_return_wit_1 : p086_anti_shuffle_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p086_anti_shuffle_return_wit_2 : p086_anti_shuffle_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_12_pure : p086_anti_shuffle_partial_solve_wit_12_pure.
Proof.
  pre_process.
  destruct H as [Hlen _].
  entailer!.
  lia.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_13_pure : p086_anti_shuffle_partial_solve_wit_13_pure.
Proof.
  pre_process.
  destruct H as [Hlen _].
  entailer!.
  lia.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_18_pure : p086_anti_shuffle_partial_solve_wit_18_pure.
Proof.
  pre_process.
  destruct H as [Hlen _].
  entailer!.
  lia.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_19_pure : p086_anti_shuffle_partial_solve_wit_19_pure.
Proof.
  pre_process.
  destruct H as [Hlen _].
  entailer!.
  lia.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_20_pure : p086_anti_shuffle_partial_solve_wit_20_pure.
Proof.
  pre_process.
  destruct H as [Hlen _].
  entailer!.
  lia.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_21_pure : p086_anti_shuffle_partial_solve_wit_21_pure.
Proof.
  pre_process.
  destruct H as [Hlen _].
  entailer!.
  lia.
Qed.
