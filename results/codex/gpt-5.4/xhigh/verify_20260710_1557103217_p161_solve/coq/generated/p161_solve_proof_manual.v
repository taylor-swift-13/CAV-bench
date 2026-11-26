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
From SimpleC.EE.CAV.verify_20260710_1557103217_p161_solve Require Import p161_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p161_solve.
Local Open Scope sac.

Lemma proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold contains_letter_prefix, contains_letter_list.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite H9.
      unfold contains_letter_prefix, contains_letter.
      rewrite firstn_all2.
      * reflexivity.
      * rewrite Zlength_correct in H2. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4 : p161_solve_entail_wit_4.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg out (len + 1)).
    rewrite CharArray.full_empty.
    cancel.
    split_pure_spatial.
    + cancel.
    + entailer_pure.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_5_1 : p161_solve_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_5_2 : p161_solve_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_5_3 : p161_solve_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_5_4 : p161_solve_entail_wit_5_4.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_5_5 : p161_solve_entail_wit_5_5.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists out_prefix.
  split_pure_spatial.
  - rewrite H11.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out len out_prefix).
  - split_pure_and_solve.
Qed.

Lemma proof_of_p161_solve_entail_wit_7 : p161_solve_entail_wit_7.
Proof.
  pre_process.
  assert (has_letter = 0).
  {
    rewrite H6.
    unfold contains_letter.
    destruct (contains_letter_list l); lia.
  }
  subst has_letter.
  split_pure_spatial.
  - replace (len - 0) with len by lia.
    replace (rev (sublist len len l)) with (@nil Z).
    2:{
      unfold sublist.
      replace (Z.to_nat (len - len)) with 0%nat by lia.
      simpl.
      reflexivity.
    }
    rewrite CharArray.full_empty.
    sep_apply_l_atomic (CharArray.undef_full_to_undef_seg out (len + 1)).
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_8 : p161_solve_entail_wit_8.
Proof.
  pre_process.
  assert (Hcur :
    Znth (len - 1 - i) (l ++ 0 :: nil) 0 =
    Znth (len - 1 - i) l 0).
  {
    rewrite app_Znth1; try lia.
    reflexivity.
  }
  assert (Hsplit :
    sublist (len - (i + 1)) len l =
    Znth (len - 1 - i) l 0 :: sublist (len - i) len l).
  {
    rewrite (sublist_split (len - (i + 1)) len (len - i) l) by lia.
    replace (len - i) with (len - (i + 1) + 1) by lia.
    rewrite (sublist_single 0 (len - (i + 1)) l) by lia.
    reflexivity.
  }
  assert (Hrev :
    rev (sublist (len - (i + 1)) len l) =
    rev (sublist (len - i) len l) ++ Znth (len - 1 - i) l 0 :: nil).
  {
    rewrite Hsplit.
    simpl.
    reflexivity.
  }
  split_pure_spatial.
  - rewrite Hrev.
    rewrite Hcur.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_9 : p161_solve_entail_wit_9.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  split_pure_spatial.
  - replace (len - len) with 0 by lia.
    replace (sublist 0 len l) with l.
    2:{
      unfold sublist.
      rewrite firstn_all2.
      * reflexivity.
      * rewrite Zlength_correct in H2. lia.
    }
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p161_solve_return_wit_2 : p161_solve_return_wit_2.
Proof. Admitted. 
