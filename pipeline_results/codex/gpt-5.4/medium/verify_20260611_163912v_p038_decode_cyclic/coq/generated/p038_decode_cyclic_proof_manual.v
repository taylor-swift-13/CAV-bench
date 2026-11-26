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
From SimpleC.EE.CAV.verify_20260611_163912v_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p038_decode_cyclic.
Local Open Scope sac.

Lemma proof_of_p038_decode_cyclic_safety_wit_3 : p038_decode_cyclic_safety_wit_3.
Proof.
  pre_process.
  Intros full_v.
  split_pures.
  - dump_pre_spatial.
    subst retval.
    assert (Hle : (len ÷ 3) * 3 <= len).
    { replace ((len ÷ 3) * 3) with (3 * (len ÷ 3)) by lia.
      pose proof (Z.mul_quot_le len 3 H2 ltac:(lia)) as Hq.
      lia.
    }
    eapply Z.le_trans.
    + exact Hle.
    + lia.
  - dump_pre_spatial.
    subst retval.
    assert (Hdiv_nonneg : 0 <= len ÷ 3) by (apply Z.quot_pos; lia).
    assert (Hnonneg : 0 <= (len ÷ 3) * 3) by nia.
    eapply Z.le_trans with (m := 0).
    + lia.
    + exact Hnonneg.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_1 : p038_decode_cyclic_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - subst retval.
    cancel ((( &( "n" ) )) # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (len + 1)).
    rewrite CharArray.full_empty.
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. reflexivity.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. subst retval. reflexivity.
    + dump_pre_spatial. subst retval.
      assert (Hdiv_nonneg : 0 <= len ÷ 3) by (apply Z.quot_pos; lia).
      nia.
    + dump_pre_spatial. subst retval.
      assert (Hle : (len ÷ 3) * 3 <= len).
      { replace ((len ÷ 3) * 3) with (3 * (len ÷ 3)) by lia.
        pose proof (Z.mul_quot_le len 3 H2 ltac:(lia)) as Hq.
        lia.
      }
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. intros k Hk. lia.
    + dump_pre_spatial. intros k Hk. lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_2 : p038_decode_cyclic_entail_wit_2.
Proof.
  pre_process.
  Exists out0_2.
  split_pure_spatial.
  - cancel (CharArray.full out i out0_2).
    cancel (CharArray.undef_seg out i (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_3 : p038_decode_cyclic_entail_wit_3.
Proof.
  pre_process.
  Exists out0_2.
  split_pure_spatial.
  - cancel (CharArray.full out i out0_2).
    cancel (CharArray.undef_seg out i (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (assert (Hi1 : 1 <= i) by (destruct (Z.eq_dec i 0); subst; nia); lia).
Qed.
