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
From SimpleC.EE.CAV.verify_20260623_185232335_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p038_decode_cyclic.
Local Open Scope sac.

Lemma proof_of_p038_decode_cyclic_safety_wit_3 : p038_decode_cyclic_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hdiv: (len / 3) * 3 <= len) by (apply Z.mul_div_le; lia).
    lia.
  - dump_pre_spatial.
    assert (Hdiv: 0 <= len / 3) by (apply Z.div_pos; lia).
    assert (Hnonneg: 0 <= (len / 3) * 3) by lia.
    lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_1 : p038_decode_cyclic_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (retval + 1)).
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i retval_2 0 0 (retval + 1)).
    + dump_pre_spatial. lia.
    + cancel (CharArray.undef_missing_i retval_2 0 0 (retval + 1)).
      apply_sepcon_adjoint.
      elim_emp.
      cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H0. f_equal. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_2 : p038_decode_cyclic_entail_wit_2.
Proof.
  pre_process.
  Exists out_l_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 i out_l_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hpos: 0 <= i) by lia.
      assert (Hlt: i + 2 < len + 1).
      { assert (Hbound: i < len) by lia.
        lia. }
      split; lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_3 : p038_decode_cyclic_entail_wit_3.
Proof.
  pre_process.
  Exists out_l_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 i out_l_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hpos: 0 <= i - 1) by (assert (Hpos_i: 0 <= i) by lia; lia).
      assert (Hlt: i - 1 < len + 1) by lia.
      split; lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_5_1 : p038_decode_cyclic_entail_wit_5_1.
Proof.
  pre_process.
  Exists (app out_l_prefix_2 (cons (Znth (i + 2) (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 (i + 1) (app out_l_prefix_2 (cons (Znth (i + 2) (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H5.
      lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_5_2 : p038_decode_cyclic_entail_wit_5_2.
Proof.
  pre_process.
  Exists (app out_l_prefix_2 (cons (Znth (i - 1) (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 (i + 1) (app out_l_prefix_2 (cons (Znth (i - 1) (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H5.
      lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_5_3 : p038_decode_cyclic_entail_wit_5_3.
Proof.
  pre_process.
  Exists (app out_l_prefix_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 (i + 1) (app out_l_prefix_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H5.
      lia.
Qed.

Lemma proof_of_p038_decode_cyclic_return_wit_1 : p038_decode_cyclic_return_wit_1.
Proof.
  pre_process.
  Exists out_l_prefix.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.seg_to_full out 0 (len + 1) (app out_l_prefix (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_prefix (cons 0 nil))).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      auto.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hnz: Znth k l 0 <> 0).
      { apply H4. lia. }
      auto.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H5.
      assert (Hi_eq: i = len) by lia.
      rewrite Hi_eq.
      reflexivity.
    + dump_pre_spatial.
      assert (Hi_eq: i = len) by lia.
      rewrite Hi_eq.
      Admitted. 

