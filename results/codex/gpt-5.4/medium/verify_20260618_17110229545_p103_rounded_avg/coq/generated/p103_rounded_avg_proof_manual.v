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
From SimpleC.EE.CAV.verify_20260618_17110229545_p103_rounded_avg Require Import p103_rounded_avg_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p103_rounded_avg.
Local Open Scope sac.

Lemma proof_of_p103_rounded_avg_safety_wit_16 : p103_rounded_avg_safety_wit_16.
Proof.
  pre_process.
  Intros; subst; entailer!.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_20 : p103_rounded_avg_safety_wit_20.
Proof.
  pre_process.
  Intros; subst; entailer!.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_24 : p103_rounded_avg_safety_wit_24.
Proof.
  pre_process.
  Intros; subst; entailer!.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_31 : p103_rounded_avg_safety_wit_31.
Proof.
  pre_process.
  Intros; subst; entailer!.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  unfold repeat_Z.
  simpl.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (digits + 1)).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_5 : p103_rounded_avg_entail_wit_5.
Proof.
  pre_process.
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (total + 1)).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_6 : p103_rounded_avg_entail_wit_6.
Proof.
  pre_process.
  assert (i = total + 1) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty out (total + 1)).
  rewrite sepcon_emp_equiv.
  cancel (CharArray.full out (total + 1) (app (repeat_Z 0 total) (cons 0 nil))).
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_7 : p103_rounded_avg_entail_wit_7.
Proof.
  pre_process.
  Left.
  Exists (repeat_Z 0 total).
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (app (repeat_Z 0 total) (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + unfold binary_fill_full_state, base_fill_full_state, base_fill_state.
      dump_pre_spatial.
      exists nil.
      split.
      * split; [lia|].
        split; [lia|].
        split.
        -- rewrite H10, H9. reflexivity.
        -- rewrite H10, H9. rewrite app_nil_r. reflexivity.
      * simpl. rewrite app_nil_r. reflexivity.
    + dump_pre_spatial.
      rewrite H9. reflexivity.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_8 : p103_rounded_avg_entail_wit_8.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_9 : p103_rounded_avg_entail_wit_9.
Proof.
  pre_process.
Admitted.

Lemma proof_of_p103_rounded_avg_return_wit_1 : p103_rounded_avg_return_wit_1.
Proof.
  pre_process.
Admitted.

Lemma proof_of_p103_rounded_avg_return_wit_2 : p103_rounded_avg_return_wit_2.
Proof.
  pre_process.
Admitted.
