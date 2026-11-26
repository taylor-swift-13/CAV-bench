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
From SimpleC.EE.CAV.verify_20260712_1609397036_p160_do_algebra Require Import p160_do_algebra_goal.
From SimpleC.EE.CAV.verify_20260712_1609397036_p160_do_algebra Require Import p160_do_algebra_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p160_do_algebra.
Local Open Scope sac.

Lemma proof_of_operator_code_return_wit_1_split_goal_1 : operator_code_return_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold operator_payload_valid_160 in PreH5.
  unfold operator_code_payload_160.
  destruct PreH5 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. vm_compute in PreH2. contradiction.
  - subst payload. entailer!.
  - subst payload. vm_compute in PreH4. contradiction.
  - subst payload. vm_compute in PreH3. contradiction.
  - subst payload. vm_compute in PreH4. contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_1 : operator_code_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold operator_payload_valid_160 in PreH4.
  unfold operator_code_payload_160.
  destruct PreH4 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. vm_compute in PreH1. contradiction.
  - subst payload. reflexivity.
  - subst payload. vm_compute in PreH3. contradiction.
  - subst payload. vm_compute in PreH2. contradiction.
  - subst payload. vm_compute in PreH3. contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_2_split_goal_1 : operator_code_return_wit_2_split_goal_1.
Proof.
  pre_process.
  unfold operator_payload_valid_160 in PreH5.
  unfold operator_code_payload_160.
  destruct PreH5 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. entailer!.
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH4. contradiction.
  - subst payload. vm_compute in PreH3. contradiction.
  - subst payload. vm_compute in PreH4. contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_2 : operator_code_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold operator_payload_valid_160 in PreH4.
  unfold operator_code_payload_160.
  destruct PreH4 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. reflexivity.
  - subst payload. vm_compute in PreH1. discriminate.
  - subst payload. vm_compute in PreH3. contradiction.
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH3. contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_3_split_goal_1 : operator_code_return_wit_3_split_goal_1.
Proof.
  pre_process.
  unfold operator_payload_valid_160 in PreH4.
  unfold operator_code_payload_160.
  destruct PreH4 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH3. contradiction.
  - subst payload. entailer!.
  - subst payload. vm_compute in PreH3. contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_3 : operator_code_return_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold operator_payload_valid_160 in PreH3.
  unfold operator_code_payload_160.
  destruct PreH3 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. vm_compute in PreH1. discriminate.
  - subst payload. vm_compute in PreH1. discriminate.
  - subst payload. vm_compute in PreH2. contradiction.
  - subst payload. reflexivity.
  - subst payload. vm_compute in PreH2. contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_4_split_goal_1 : operator_code_return_wit_4_split_goal_1.
Proof.
  pre_process.
  unfold operator_payload_valid_160 in PreH4.
  unfold operator_code_payload_160.
  destruct PreH4 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. vm_compute in PreH3. discriminate.
  - subst payload. vm_compute in PreH3. discriminate.
  - subst payload. entailer!.
  - subst payload. vm_compute in PreH3. discriminate.
  - subst payload. vm_compute in PreH2. contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_4 : operator_code_return_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold operator_payload_valid_160 in PreH3.
  unfold operator_code_payload_160.
  destruct PreH3 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. reflexivity.
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH1. contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_5_split_goal_1 : operator_code_return_wit_5_split_goal_1.
Proof.
  pre_process.
  unfold operator_payload_valid_160 in PreH4.
  unfold operator_code_payload_160.
  destruct PreH4 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. vm_compute in PreH3. discriminate.
  - subst payload. vm_compute in PreH3. discriminate.
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH3. discriminate.
  - subst payload. entailer!.
Qed.

Lemma proof_of_operator_code_return_wit_5 : operator_code_return_wit_5.
Proof.
  pre_process.
  entailer!.
  unfold operator_payload_valid_160 in PreH3.
  unfold operator_code_payload_160.
  destruct PreH3 as [_ [_ [Hplus | [Hminus | [Hmul | [Hdiv | Hpow]]]]]].
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. vm_compute in PreH1. discriminate.
  - subst payload. vm_compute in PreH2. discriminate.
  - subst payload. reflexivity.
Qed.

Lemma proof_of_int_pow_safety_wit_3_split_goal_1 : int_pow_safety_wit_3_split_goal_1.
Proof.
  pre_process.
  unfold pow_prefix_safe_160 in PreH6.
  destruct PreH6 as [_ Hpow].
  assert (Hstep : result * base_pre = Zpow_160 base_pre (i + 1)).
  {
    subst result.
    unfold Zpow_160.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    ring.
  }
  rewrite Hstep.
  entailer!.
  pose proof (Hpow (i + 1) ltac:(lia)) as Hrange.
  unfold int_range_160 in Hrange.
  lia.
Qed.

Lemma proof_of_int_pow_safety_wit_3_split_goal_2 : int_pow_safety_wit_3_split_goal_2.
Proof.
  pre_process.
  unfold pow_prefix_safe_160 in PreH6.
  destruct PreH6 as [_ Hpow].
  assert (Hstep : result * base_pre = Zpow_160 base_pre (i + 1)).
  {
    subst result.
    unfold Zpow_160.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    ring.
  }
  rewrite Hstep.
  entailer!.
  pose proof (Hpow (i + 1) ltac:(lia)) as Hrange.
  unfold int_range_160 in Hrange.
  lia.
Qed.

Lemma proof_of_int_pow_safety_wit_3 : int_pow_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  - unfold pow_prefix_safe_160 in PreH6.
    destruct PreH6 as [_ Hpow].
    assert (Hstep : result * base_pre = Zpow_160 base_pre (i + 1)).
    {
      subst result.
      unfold Zpow_160.
      rewrite Z.pow_add_r by lia.
      rewrite Z.pow_1_r.
      ring.
    }
    rewrite Hstep.
    pose proof (Hpow (i + 1) ltac:(lia)) as Hrange.
    unfold int_range_160 in Hrange.
    lia.
  - unfold pow_prefix_safe_160 in PreH6.
    destruct PreH6 as [_ Hpow].
    assert (Hstep : result * base_pre = Zpow_160 base_pre (i + 1)).
    {
      subst result.
      unfold Zpow_160.
      rewrite Z.pow_add_r by lia.
      rewrite Z.pow_1_r.
      ring.
    }
    rewrite Hstep.
    pose proof (Hpow (i + 1) ltac:(lia)) as Hrange.
    unfold int_range_160 in Hrange.
    lia.
Qed.

Lemma proof_of_int_pow_entail_wit_1_split_goal_1 : int_pow_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_int_pow_entail_wit_1 : int_pow_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_int_pow_entail_wit_2_split_goal_1 : int_pow_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  subst result.
  unfold Zpow_160.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_1_r.
  ring.
Qed.

Lemma proof_of_int_pow_entail_wit_2 : int_pow_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  subst result.
  unfold Zpow_160.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_1_r.
  ring.
Qed.

Lemma proof_of_int_pow_return_wit_1_split_goal_1 : int_pow_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (i = exp_pre) by lia.
  subst i.
  exact PreH7.
Qed.

Lemma proof_of_int_pow_return_wit_1 : int_pow_return_wit_1.
Proof.
  pre_process.
  entailer!.
  assert (i = exp_pre) by lia.
  subst i.
  exact PreH7.
Qed.

Lemma proof_of_eval_range_safety_wit_13_split_goal_1 : eval_range_safety_wit_13_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_13_split_goal_2 : eval_range_safety_wit_13_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_13 : eval_range_safety_wit_13.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_14_split_goal_1 : eval_range_safety_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_14_split_goal_2 : eval_range_safety_wit_14_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_14 : eval_range_safety_wit_14.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_27_split_goal_1 : eval_range_safety_wit_27_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_27_split_goal_2 : eval_range_safety_wit_27_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_27 : eval_range_safety_wit_27.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_28_split_goal_1 : eval_range_safety_wit_28_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_28_split_goal_2 : eval_range_safety_wit_28_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_28 : eval_range_safety_wit_28.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_1_split_goal_1 : eval_range_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_1 : eval_range_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_1_split_goal_1 : eval_range_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_2_1 : eval_range_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_2_split_goal_1 : eval_range_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_2_2 : eval_range_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_3_split_goal_1 : eval_range_entail_wit_2_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_2_3 : eval_range_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_3_split_goal_1 : eval_range_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_3_split_goal_2 : eval_range_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_3_split_goal_3 : eval_range_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_3 : eval_range_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_4_split_goal_1 : eval_range_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_4 : eval_range_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_1_split_goal_1 : eval_range_entail_wit_5_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_5_1 : eval_range_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_2_split_goal_1 : eval_range_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_5_2 : eval_range_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_3_split_goal_1 : eval_range_entail_wit_5_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_5_3 : eval_range_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_6_split_goal_1 : eval_range_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_6_split_goal_2 : eval_range_entail_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_6_split_goal_3 : eval_range_entail_wit_6_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_6 : eval_range_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_7_split_goal_1 : eval_range_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_7 : eval_range_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_8_1_split_goal_1 : eval_range_entail_wit_8_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_8_1 : eval_range_entail_wit_8_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_8_2_split_goal_1 : eval_range_entail_wit_8_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_8_2 : eval_range_entail_wit_8_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_8_3_split_goal_1 : eval_range_entail_wit_8_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_8_3 : eval_range_entail_wit_8_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_9_split_goal_1 : eval_range_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_9_split_goal_2 : eval_range_entail_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_9_split_goal_3 : eval_range_entail_wit_9_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_9 : eval_range_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_1_split_goal_1 : eval_range_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_1_split_goal_spatial : eval_range_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_1 : eval_range_return_wit_1.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_2_split_goal_1 : eval_range_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_2_split_goal_spatial : eval_range_return_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_2 : eval_range_return_wit_2.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_3_split_goal_1 : eval_range_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_3_split_goal_spatial : eval_range_return_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_3 : eval_range_return_wit_3.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_4_split_goal_1 : eval_range_return_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_4_split_goal_spatial : eval_range_return_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_4 : eval_range_return_wit_4.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_5_split_goal_1 : eval_range_return_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_5_split_goal_spatial : eval_range_return_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_5 : eval_range_return_wit_5.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_6_split_goal_1 : eval_range_return_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_6_split_goal_spatial : eval_range_return_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_6 : eval_range_return_wit_6.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_7_split_goal_1 : eval_range_return_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_7 : eval_range_return_wit_7.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_4_pure_split_goal_1 : eval_range_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_4_pure : eval_range_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_5_pure_split_goal_1 : eval_range_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_5_pure : eval_range_partial_solve_wit_5_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_9_pure_split_goal_1 : eval_range_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_9_pure : eval_range_partial_solve_wit_9_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_10_pure_split_goal_1 : eval_range_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_10_pure : eval_range_partial_solve_wit_10_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_13_pure_split_goal_1 : eval_range_partial_solve_wit_13_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_13_pure : eval_range_partial_solve_wit_13_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_14_pure_split_goal_1 : eval_range_partial_solve_wit_14_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_14_pure : eval_range_partial_solve_wit_14_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_1 : eval_range_partial_solve_wit_15_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_2 : eval_range_partial_solve_wit_15_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_3 : eval_range_partial_solve_wit_15_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure : eval_range_partial_solve_wit_15_pure.
Proof. Admitted. 

Lemma proof_of_do_algebra_safety_wit_6_split_goal_1 : do_algebra_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_safety_wit_6_split_goal_2 : do_algebra_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_do_algebra_safety_wit_6 : do_algebra_safety_wit_6.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_1_split_goal_1 : do_algebra_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_1 : do_algebra_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_2_split_goal_1 : do_algebra_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_2 : do_algebra_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_3 : do_algebra_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_spatial : do_algebra_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2 : do_algebra_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_3_split_goal_1 : do_algebra_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3_split_goal_2 : do_algebra_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3_split_goal_3 : do_algebra_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3_split_goal_4 : do_algebra_entail_wit_3_split_goal_4.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3_split_goal_5 : do_algebra_entail_wit_3_split_goal_5.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3_split_goal_6 : do_algebra_entail_wit_3_split_goal_6.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3_split_goal_spatial : do_algebra_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3 : do_algebra_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_4_split_goal_spatial : do_algebra_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_4 : do_algebra_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_do_algebra_return_wit_1_split_goal_1 : do_algebra_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_return_wit_1 : do_algebra_return_wit_1.
Proof. Admitted. 

Lemma proof_of_do_algebra_partial_solve_wit_5_pure_split_goal_1 : do_algebra_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_5_pure_split_goal_2 : do_algebra_partial_solve_wit_5_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_5_pure_split_goal_3 : do_algebra_partial_solve_wit_5_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_5_pure_split_goal_4 : do_algebra_partial_solve_wit_5_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_5_pure_split_goal_5 : do_algebra_partial_solve_wit_5_pure_split_goal_5.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_5_pure : do_algebra_partial_solve_wit_5_pure.
Proof. Admitted. 

Lemma proof_of_do_algebra_partial_solve_wit_6_pure_split_goal_1 : do_algebra_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_6_pure_split_goal_2 : do_algebra_partial_solve_wit_6_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_6_pure_split_goal_3 : do_algebra_partial_solve_wit_6_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_6_pure_split_goal_4 : do_algebra_partial_solve_wit_6_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_6_pure : do_algebra_partial_solve_wit_6_pure.
Proof. Admitted. 
