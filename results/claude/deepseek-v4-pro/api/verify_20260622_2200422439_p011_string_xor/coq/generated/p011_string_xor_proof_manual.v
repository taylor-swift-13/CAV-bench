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
From SimpleC.EE.CAV.verify_20260622_2200422439_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
	pre_process.
	rewrite (CharArray.full_empty retval_2 0).
	split_pure_spatial.
	- cancel (CharArray.undef_seg retval_2 0 (retval + 1)).
	  cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
	  cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
	- split_pures.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. exact H1.
	  + dump_pre_spatial. exact H7.
	  + dump_pre_spatial. exact H8.
	  + dump_pre_spatial. exact H12.
	  + dump_pre_spatial. exact H17.
	  + dump_pre_spatial. exact H18.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
	pre_process.
	rewrite (CharArray.full_empty retval_2 0).
	split_pure_spatial.
	- cancel (CharArray.undef_seg retval_2 0 (retval + 1)).
	  cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
	  cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
	- split_pures.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. exact H1.
	  + dump_pre_spatial. exact H7.
	  + dump_pre_spatial. exact H8.
	  + dump_pre_spatial. exact H12.
	  + dump_pre_spatial. exact H17.
	  + dump_pre_spatial. exact H18.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof.
	pre_process.
	split_pure_spatial.
	- cancel (CharArray.full output (i + 1) (app out_prefix_2 (cons 48 nil))).
	  cancel (CharArray.undef_seg output (i + 1) (n + 1)).
	  cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
	  cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
	- split_pures.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. exact H1.
	  + dump_pre_spatial. exact H2.
	  + dump_pre_spatial. exact H3.
	  + dump_pre_spatial. exact H4.
	  + dump_pre_spatial. exact H5.
	  + dump_pre_spatial. exact H6.
	  + dump_pre_spatial. exact H7.
	  + dump_pre_spatial. exact H8.
	  + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof.
	pre_process.
	split_pure_spatial.
	- cancel (CharArray.full output (i + 1) (app out_prefix_2 (cons 49 nil))).
	  cancel (CharArray.undef_seg output (i + 1) (n + 1)).
	  cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
	  cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
	- split_pures.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. exact H1.
	  + dump_pre_spatial. exact H2.
	  + dump_pre_spatial. exact H3.
	  + dump_pre_spatial. exact H4.
	  + dump_pre_spatial. exact H5.
	  + dump_pre_spatial. exact H6.
	  + dump_pre_spatial. exact H7.
	  + dump_pre_spatial. exact H8.
	  + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
	pre_process.
	assert (i = n_2) by lia.
	subst i.
	rewrite (CharArray.undef_seg_empty output (n_2 + 1)).
	rewrite sepcon_emp_equiv.
	split_pure_spatial.
	- cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
	  cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
	- split_pures.
	  + dump_pre_spatial. exact H4.
	  + dump_pre_spatial. exact H5.
	  + dump_pre_spatial. exact H6.
	  + dump_pre_spatial. exact H7.
	  + dump_pre_spatial. exact H8.
	  + dump_pre_spatial. exact H9.
	  + dump_pre_spatial. exact H10.
	  + dump_pre_spatial. exact H11.
Qed.
