Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260713_06003923182_p160_do_algebra Require Import p160_do_algebra_goal.
From SimpleC.EE.CAV.verify_20260713_06003923182_p160_do_algebra Require Import p160_do_algebra_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p160_do_algebra.
Local Open Scope sac.

Ltac solve_operator_payload_case :=
  unfold operator_code_payload_160;
  unfold c_string in *;
  repeat match goal with
  | H : operator_payload_valid_160 _ |- _ =>
      unfold operator_payload_valid_160 in H
  | H : valid_string ?payload /\
        string_length ?payload < INT_MAX /\
        (_ \/ _ \/ _ \/ _ \/ _) |- _ =>
      destruct H as [_ [_ [Hp | [Hp | [Hp | [Hp | Hp]]]]]];
      repeat match goal with
      | Heq : ?x = _ |- _ => subst x
      | Heq : _ = ?x |- _ => subst x
      end;
      vm_compute in *;
      try congruence;
      try lia
  end.

Ltac solve_int_pow_step_eq :=
  match goal with
  | Hres : ?result = Zpow_160 ?base ?i |- _ =>
      let Hres' := fresh "Hres" in
      pose proof Hres as Hres';
      replace (result * base) with (Zpow_160 base (i + 1));
      [ reflexivity
      | rewrite Hres';
        unfold Zpow_160;
        rewrite Z.mul_comm;
        symmetry;
        apply Z.pow_succ_r;
        lia
      ]
  end.

Ltac solve_int_pow_bound :=
  match goal with
  | Hpow : pow_prefix_safe_160 ?base ?exp,
    Hres : ?result = Zpow_160 ?base ?i |- _ =>
      let Hres' := fresh "Hres" in
      pose proof Hres as Hres';
      unfold pow_prefix_safe_160 in Hpow;
      destruct Hpow as [_ Hpow];
      pose proof (Hpow (i + 1) ltac:(lia)) as Hrange;
      unfold int_range_160 in Hrange;
      replace (result * base) with (Zpow_160 base (i + 1)) in Hrange;
      [ lia
      | rewrite Hres';
        unfold Zpow_160;
        rewrite Z.mul_comm;
        symmetry;
        apply Z.pow_succ_r;
        lia
      ]
  end.

Lemma proof_of_operator_code_return_wit_1_split_goal_1 : operator_code_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_1 : operator_code_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_2_split_goal_1 : operator_code_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_2 : operator_code_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_3_split_goal_1 : operator_code_return_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_3 : operator_code_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_4_split_goal_1 : operator_code_return_wit_4_split_goal_1.
Proof.
  pre_process.
  entailer!.
  solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_4 : operator_code_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_5_split_goal_1 : operator_code_return_wit_5_split_goal_1.
Proof.
  pre_process.
  entailer!.
  solve_operator_payload_case.
Qed.

Lemma proof_of_operator_code_return_wit_5 : operator_code_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    solve_operator_payload_case.
Qed.

Lemma proof_of_int_pow_safety_wit_3_split_goal_1 : int_pow_safety_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  pose proof PreH7 as Hres.
  unfold pow_prefix_safe_160 in PreH4.
  destruct PreH4 as [_ Hpow].
  pose proof (Hpow (i + 1) ltac:(lia)) as Hrange.
  unfold int_range_160 in Hrange.
  replace (result * base_pre) with (Zpow_160 base_pre (i + 1)).
  - lia.
  - rewrite Hres.
    unfold Zpow_160.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z.pow_succ_r by lia.
    rewrite Z.mul_comm.
    reflexivity.
Qed.

Lemma proof_of_int_pow_safety_wit_3_split_goal_2 : int_pow_safety_wit_3_split_goal_2.
Proof.
  pre_process.
  entailer!.
  pose proof PreH7 as Hres.
  unfold pow_prefix_safe_160 in PreH4.
  destruct PreH4 as [_ Hpow].
  pose proof (Hpow (i + 1) ltac:(lia)) as Hrange.
  unfold int_range_160 in Hrange.
  replace (result * base_pre) with (Zpow_160 base_pre (i + 1)).
  - lia.
  - rewrite Hres.
    unfold Zpow_160.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z.pow_succ_r by lia.
    rewrite Z.mul_comm.
    reflexivity.
Qed.

Lemma proof_of_int_pow_safety_wit_3 : int_pow_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  - pose proof PreH7 as Hres.
    unfold pow_prefix_safe_160 in PreH4.
    destruct PreH4 as [_ Hpow].
    pose proof (Hpow (i + 1) ltac:(lia)) as Hrange.
    unfold int_range_160 in Hrange.
    replace (result * base_pre) with (Zpow_160 base_pre (i + 1)).
    + lia.
    + rewrite Hres.
      unfold Zpow_160.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z.pow_succ_r by lia.
      rewrite Z.mul_comm.
      reflexivity.
  - pose proof PreH7 as Hres.
    unfold pow_prefix_safe_160 in PreH4.
    destruct PreH4 as [_ Hpow].
    pose proof (Hpow (i + 1) ltac:(lia)) as Hrange.
    unfold int_range_160 in Hrange.
    replace (result * base_pre) with (Zpow_160 base_pre (i + 1)).
    + lia.
    + rewrite Hres.
      unfold Zpow_160.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z.pow_succ_r by lia.
      rewrite Z.mul_comm.
      reflexivity.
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
  pose proof PreH7 as Hres.
  replace (result * base_pre) with (Zpow_160 base_pre (i + 1)).
  - reflexivity.
  - rewrite Hres.
    unfold Zpow_160.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z.pow_succ_r by lia.
    rewrite Z.mul_comm.
    reflexivity.
Qed.

Lemma proof_of_int_pow_entail_wit_2 : int_pow_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    pose proof PreH7 as Hres.
    replace (result * base_pre) with (Zpow_160 base_pre (i + 1)).
    + reflexivity.
    + rewrite Hres.
      unfold Zpow_160.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z.pow_succ_r by lia.
      rewrite Z.mul_comm.
      reflexivity.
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
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (i = exp_pre) by lia.
    subst i.
    exact PreH7.
Qed.

Lemma proof_of_eval_range_safety_wit_10_split_goal_1 : eval_range_safety_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_10_split_goal_2 : eval_range_safety_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_10 : eval_range_safety_wit_10.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_14_split_goal_1 : eval_range_safety_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_14_split_goal_2 : eval_range_safety_wit_14_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_14 : eval_range_safety_wit_14.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_15_split_goal_1 : eval_range_safety_wit_15_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_15_split_goal_2 : eval_range_safety_wit_15_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_15 : eval_range_safety_wit_15.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_16_split_goal_1 : eval_range_safety_wit_16_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_16_split_goal_2 : eval_range_safety_wit_16_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_16 : eval_range_safety_wit_16.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_17_split_goal_1 : eval_range_safety_wit_17_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_17_split_goal_2 : eval_range_safety_wit_17_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_17 : eval_range_safety_wit_17.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_27_split_goal_1 : eval_range_safety_wit_27_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_27_split_goal_2 : eval_range_safety_wit_27_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_27 : eval_range_safety_wit_27.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_31_split_goal_1 : eval_range_safety_wit_31_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_31_split_goal_2 : eval_range_safety_wit_31_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_31 : eval_range_safety_wit_31.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_32_split_goal_1 : eval_range_safety_wit_32_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_32_split_goal_2 : eval_range_safety_wit_32_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_32 : eval_range_safety_wit_32.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_34_split_goal_1 : eval_range_safety_wit_34_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_34_split_goal_2 : eval_range_safety_wit_34_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_34 : eval_range_safety_wit_34.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_45_split_goal_1 : eval_range_safety_wit_45_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_45_split_goal_2 : eval_range_safety_wit_45_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_45 : eval_range_safety_wit_45.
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

Lemma proof_of_eval_range_entail_wit_9_split_goal_4 : eval_range_entail_wit_9_split_goal_4.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_9_split_goal_5 : eval_range_entail_wit_9_split_goal_5.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_9_split_goal_6 : eval_range_entail_wit_9_split_goal_6.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_9_split_goal_7 : eval_range_entail_wit_9_split_goal_7.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_9 : eval_range_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_1_split_goal_1 : eval_range_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_1 : eval_range_return_wit_1.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_2_split_goal_1 : eval_range_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_2 : eval_range_return_wit_2.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_3_split_goal_1 : eval_range_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_3 : eval_range_return_wit_3.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_4_split_goal_1 : eval_range_return_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_4 : eval_range_return_wit_4.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_5_split_goal_1 : eval_range_return_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_5 : eval_range_return_wit_5.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_6_split_goal_1 : eval_range_return_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_6 : eval_range_return_wit_6.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_7_split_goal_1 : eval_range_return_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_7 : eval_range_return_wit_7.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_8_split_goal_1 : eval_range_return_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_8 : eval_range_return_wit_8.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_9_split_goal_1 : eval_range_return_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_9 : eval_range_return_wit_9.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_10_split_goal_1 : eval_range_return_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_10 : eval_range_return_wit_10.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_11_split_goal_1 : eval_range_return_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_11 : eval_range_return_wit_11.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_4_pure_split_goal_1 : eval_range_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_4_pure_split_goal_2 : eval_range_partial_solve_wit_4_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_4_pure_split_goal_3 : eval_range_partial_solve_wit_4_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_4_pure : eval_range_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_5_pure_split_goal_1 : eval_range_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_5_pure_split_goal_2 : eval_range_partial_solve_wit_5_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_5_pure_split_goal_3 : eval_range_partial_solve_wit_5_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_5_pure : eval_range_partial_solve_wit_5_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_10_pure_split_goal_1 : eval_range_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_10_pure_split_goal_2 : eval_range_partial_solve_wit_10_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_10_pure_split_goal_3 : eval_range_partial_solve_wit_10_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_10_pure : eval_range_partial_solve_wit_10_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_11_pure_split_goal_1 : eval_range_partial_solve_wit_11_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_11_pure_split_goal_2 : eval_range_partial_solve_wit_11_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_11_pure_split_goal_3 : eval_range_partial_solve_wit_11_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_11_pure : eval_range_partial_solve_wit_11_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_1 : eval_range_partial_solve_wit_15_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_2 : eval_range_partial_solve_wit_15_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_3 : eval_range_partial_solve_wit_15_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure : eval_range_partial_solve_wit_15_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_16_pure_split_goal_1 : eval_range_partial_solve_wit_16_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_16_pure_split_goal_2 : eval_range_partial_solve_wit_16_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_16_pure_split_goal_3 : eval_range_partial_solve_wit_16_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_16_pure : eval_range_partial_solve_wit_16_pure.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_1_split_goal_1 : do_algebra_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_entail_wit_1 : do_algebra_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite IntArray.seg_empty.
    sep_apply IntArray.undef_full_to_undef_seg.
    entailer!.
  - entailer!.
Qed.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_1 : do_algebra_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  unfold operator_rows_well_formed_160 in PreH8.
  destruct PreH8 as [_ [[_ _] Hlookup]].
  specialize (Hlookup i ltac:(lia)).
  unfold operator_row_valid_160 in Hlookup.
  destruct Hlookup as [_ [Hvalid [Hstrlen Hcases]]].
  entailer!.
  exact (conj Hvalid (conj Hstrlen Hcases)).
Qed.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_spatial : do_algebra_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
  unfold operator_rows_well_formed_160 in PreH8.
  destruct PreH8 as [Hrows_len _].
  replace (Znth i rows __default__List_Z) with (Znth i rows nil).
  - cancel.
  - apply Znth_indep.
    rewrite Hrows_len.
    lia.
Qed.

Lemma proof_of_do_algebra_entail_wit_2 : do_algebra_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    operato_pre i operato_size_pre rows).
  - entailer!; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)).
    entailer!.
    unfold operator_rows_well_formed_160 in PreH7.
    destruct PreH7 as [_ [[_ _] Hlookup]].
    specialize (Hlookup i ltac:(lia)).
    unfold operator_row_valid_160 in Hlookup.
    destruct Hlookup as [_ [Hvalid [Hstrlen Hcases]]].
    exact (conj Hvalid (conj Hstrlen Hcases)).
Qed.

Lemma proof_of_do_algebra_entail_wit_3_split_goal_spatial : do_algebra_entail_wit_3_split_goal_spatial.
Proof.
  pre_process.
  unfold operator_rows_well_formed_160 in PreH9.
  destruct PreH9 as [_ [[_ _] Hlookup]].
  specialize (Hlookup i ltac:(lia)).
  unfold operator_row_valid_160 in Hlookup.
  destruct Hlookup as [Hrow _].
  set (payload := row_payload_z_160 (Znth i rows nil)).
  assert (Hrow' : Znth i rows nil = c_string payload).
  { subst payload. exact Hrow. }
  replace (CharArray.full row_ptr (Zlength (Znth i rows nil))
    (Znth i rows nil)) with
    (CharArray.full row_ptr (string_length payload + 1)
      (c_string payload)).
  - subst payload. cancel.
  - rewrite Hrow'.
    subst payload.
    unfold string_length, c_string.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    change (Zlength (row_payload_z_160 (Znth i rows nil)) + 1 + 0)
      with (Zlength (row_payload_z_160 (Znth i rows nil)) + 1).
    reflexivity.
Qed.

Lemma proof_of_do_algebra_entail_wit_3 : do_algebra_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - unfold store_string.
    cancel (IntArray.seg ops 0 i (sublist 0 i (operator_codes_160 rows))).
    cancel (IntArray.undef_seg ops i operato_size_pre).
    cancel (CharPtrArray2.missing_i operato_pre operato_size_pre i row_ptr rows).
    cancel ((operato_pre + i * sizeof (PTR)) # Ptr |-> row_ptr).
    cancel (IntArray.full operand_pre operand_size_pre operands).
    unfold operator_rows_well_formed_160 in PreH8.
    destruct PreH8 as [_ [[_ _] Hlookup]].
    specialize (Hlookup i ltac:(lia)).
    unfold operator_row_valid_160 in Hlookup.
    destruct Hlookup as [Hrow _].
    set (payload := row_payload_z_160 (Znth i rows nil)).
    assert (Hrow' : Znth i rows nil = c_string payload).
    { subst payload. exact Hrow. }
    replace (CharArray.full row_ptr (Zlength (Znth i rows nil))
      (Znth i rows nil)) with
      (CharArray.full row_ptr (string_length payload + 1)
        (c_string payload)).
    + subst payload. cancel.
    + rewrite Hrow'.
      subst payload.
      unfold string_length, c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      change (Zlength (row_payload_z_160 (Znth i rows nil)) + 1 + 0)
        with (Zlength (row_payload_z_160 (Znth i rows nil)) + 1).
      reflexivity.
  - entailer!.
Qed.

Lemma proof_of_do_algebra_entail_wit_4_split_goal_1 : do_algebra_entail_wit_4_split_goal_1.
Proof.
  pre_process.
  subst retval.
  entailer!.
  rewrite helper_sublist_snoc_Z with (d := 0).
  - unfold operator_codes_160, Znth.
    rewrite map_nth_len with (dy := nil).
    + reflexivity.
    + apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      unfold operator_rows_well_formed_160 in PreH10.
      destruct PreH10 as [Hrows_len _].
      rewrite <- Zlength_correct.
      lia.
  - unfold operator_codes_160.
    rewrite Zlength_correct.
    rewrite map_length.
    rewrite <- Zlength_correct.
    unfold operator_rows_well_formed_160 in PreH10.
    destruct PreH10 as [Hrows_len _].
    rewrite Hrows_len.
    lia.
Qed.

Lemma proof_of_do_algebra_entail_wit_4_split_goal_spatial : do_algebra_entail_wit_4_split_goal_spatial.
Proof.
  pre_process.
  rewrite sizeof_ptr.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    operato_pre i operato_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows nil))
      (Znth i rows nil)) in Hmerge.
  unfold operator_rows_well_formed_160 in PreH9.
  destruct PreH9 as [_ [[_ _] Hlookup]].
  specialize (Hlookup i ltac:(lia)).
  unfold operator_row_valid_160 in Hlookup.
  destruct Hlookup as [Hrow _].
  set (payload := row_payload_z_160 (Znth i rows nil)).
  assert (Hrow' : Znth i rows nil = c_string payload).
  { subst payload. exact Hrow. }
  replace (CharArray.full row_ptr (Zlength (Znth i rows nil))
    (Znth i rows nil)) with
    (CharArray.full row_ptr (string_length payload + 1)
      (c_string payload)) in Hmerge.
  2:{
    rewrite Hrow'.
    subst payload.
    unfold string_length, c_string.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    change (Zlength (row_payload_z_160 (Znth i rows nil)) + 1 + 0)
      with (Zlength (row_payload_z_160 (Znth i rows nil)) + 1).
    reflexivity.
  }
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  subst cur_ptr.
  entailer!.
Qed.

Lemma proof_of_do_algebra_entail_wit_4 : do_algebra_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - assert (Hcodes :
        app (sublist 0 i (operator_codes_160 rows)) (retval :: nil) =
        sublist 0 (i + 1) (operator_codes_160 rows)).
    {
      subst retval.
      rewrite helper_sublist_snoc_Z with (d := 0).
      - unfold operator_codes_160, Znth.
        rewrite map_nth_len with (dy := nil).
        + reflexivity.
        + apply Nat2Z.inj_lt.
          rewrite Z2Nat.id by lia.
          unfold operator_rows_well_formed_160 in PreH11.
          destruct PreH11 as [Hrows_len _].
          rewrite <- Zlength_correct.
          lia.
      - unfold operator_codes_160.
        rewrite Zlength_correct.
        rewrite map_length.
        rewrite <- Zlength_correct.
        unfold operator_rows_well_formed_160 in PreH11.
        destruct PreH11 as [Hrows_len _].
        rewrite Hrows_len.
        lia.
    }
    rewrite <- Hcodes.
    cancel (IntArray.seg ops 0 (i + 1)
      (app (sublist 0 i (operator_codes_160 rows)) (retval :: nil))).
    cancel (IntArray.undef_seg ops (i + 1) operato_size_pre).
    cancel (IntArray.full operand_pre operand_size_pre operands).
    rewrite sizeof_ptr.
    pose proof (CharPtrArray2.missing_i_merge_to_full
      operato_pre i operato_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)) in Hmerge.
    unfold operator_rows_well_formed_160 in PreH11.
    destruct PreH11 as [_ [[_ _] Hlookup]].
    specialize (Hlookup i ltac:(lia)).
    unfold operator_row_valid_160 in Hlookup.
    destruct Hlookup as [Hrow _].
    set (payload := row_payload_z_160 (Znth i rows nil)).
    assert (Hrow' : Znth i rows nil = c_string payload).
    { subst payload. exact Hrow. }
    replace (CharArray.full row_ptr (Zlength (Znth i rows nil))
      (Znth i rows nil)) with
      (CharArray.full row_ptr (string_length payload + 1)
        (c_string payload)) in Hmerge.
    2:{
      rewrite Hrow'.
      subst payload.
      unfold string_length, c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      change (Zlength (row_payload_z_160 (Znth i rows nil)) + 1 + 0)
        with (Zlength (row_payload_z_160 (Znth i rows nil)) + 1).
      reflexivity.
    }
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    subst cur_ptr.
    entailer!.
  - entailer!.
Qed.

Lemma proof_of_do_algebra_entail_wit_5_split_goal_emp : do_algebra_entail_wit_5_split_goal_emp.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_do_algebra_entail_wit_5 : do_algebra_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply proof_of_do_algebra_entail_wit_5_split_goal_emp.
    cancel.
  - entailer!.
Qed.

Lemma proof_of_do_algebra_entail_wit_6_split_goal_spatial : do_algebra_entail_wit_6_split_goal_spatial.
Proof.
  pre_process.
  assert (i = operato_size_pre) by lia.
  subst i.
  replace (sublist 0 operato_size_pre (operator_codes_160 rows))
    with (operator_codes_160 rows).
  - sep_apply (IntArray.seg_to_full ops 0 operato_size_pre
      (operator_codes_160 rows)).
    entailer!.
  - apply sublist_self.
    unfold operator_codes_160.
    rewrite Zlength_correct.
    rewrite map_length.
    rewrite <- Zlength_correct.
    unfold operator_rows_well_formed_160 in PreH7.
    destruct PreH7 as [Hrows_len _].
    exact Hrows_len.
Qed.

Lemma proof_of_do_algebra_entail_wit_6 : do_algebra_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply proof_of_do_algebra_entail_wit_6_split_goal_spatial.
    cancel.
  - entailer!.
Qed.

Lemma proof_of_do_algebra_return_wit_1_split_goal_1 : do_algebra_return_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold do_algebra_safe_160 in PreH9.
  destruct PreH9 as [_ [_ [_ Hspec]]].
  entailer!.
  rewrite <- PreH1.
  exact Hspec.
Qed.

Lemma proof_of_do_algebra_return_wit_1 : do_algebra_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    rewrite <- PreH1.
    unfold do_algebra_safe_160 in PreH9.
    destruct PreH9 as [_ [_ [_ Hspec]]].
    exact Hspec.
Qed.

Lemma proof_of_do_algebra_partial_solve_wit_4_pure_split_goal_1 : do_algebra_partial_solve_wit_4_pure_split_goal_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  entailer!.
Qed.

Lemma proof_of_do_algebra_partial_solve_wit_4_pure_split_goal_2 : do_algebra_partial_solve_wit_4_pure_split_goal_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  entailer!.
Qed.

Lemma proof_of_do_algebra_partial_solve_wit_4_pure_split_goal_3 : do_algebra_partial_solve_wit_4_pure_split_goal_3.
Proof.
  pre_process.
  unfold do_algebra_safe_160 in PreH14.
  destruct PreH14 as [_ [_ [Hsafe _]]].
  entailer!.
  match goal with
  | Hlen : Zlength operands = operand_size_pre |- _ =>
      rewrite Hlen in Hsafe; exact Hsafe
  end.
Qed.

Lemma proof_of_do_algebra_partial_solve_wit_4_pure : do_algebra_partial_solve_wit_4_pure.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  prop_apply IntArray.full_Zlength.
  unfold do_algebra_safe_160 in PreH8.
  destruct PreH8 as [_ [_ [Hsafe _]]].
  entailer!.
  match goal with
  | Hlen : Zlength operands = operand_size_pre |- _ =>
      rewrite Hlen in Hsafe; exact Hsafe
  end.
Qed.

Lemma proof_of_do_algebra_partial_solve_wit_5_pure_split_goal_1 : do_algebra_partial_solve_wit_5_pure_split_goal_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  entailer!.
Qed.

Lemma proof_of_do_algebra_partial_solve_wit_5_pure : do_algebra_partial_solve_wit_5_pure.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  entailer!.
Qed.
