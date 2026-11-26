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
From SimpleC.EE.CAV.proof_20260713_02484811060_p160_do_algebra Require Import p160_do_algebra_goal.
From SimpleC.EE.CAV.proof_20260713_02484811060_p160_do_algebra Require Import p160_do_algebra_proof_auto.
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
  entailer!.
  unfold operator_payload_valid_160, operator_code_payload_160 in PreH5.
  destruct PreH5 as [_ [_ [H | [H | [H | [H | H]]]]]];
    subst; simpl in *; try discriminate; try contradiction; reflexivity.
Qed.

Lemma proof_of_operator_code_return_wit_1 : operator_code_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold operator_payload_valid_160, operator_code_payload_160 in PreH4.
  destruct PreH4 as [_ [_ [H | [H | [H | [H | H]]]]]];
    subst; simpl in *; try discriminate; try contradiction; reflexivity.
Qed.

Lemma proof_of_operator_code_return_wit_2_split_goal_1 : operator_code_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold operator_code_payload_160.
  unfold operator_payload_valid_160 in PreH5.
  destruct PreH5 as [_ [_ [H | [H | [H | [H | H]]]]]].
  - subst payload; reflexivity.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH4; contradiction.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH4; contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_2 : operator_code_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold operator_code_payload_160.
  unfold operator_payload_valid_160 in PreH4.
  destruct PreH4 as [_ [_ [H | [H | [H | [H | H]]]]]].
  - subst payload; reflexivity.
  - subst payload; simpl in PreH1; discriminate.
  - subst payload; simpl in PreH3; contradiction.
  - subst payload; simpl in PreH1; discriminate.
  - subst payload; simpl in PreH3; contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_3_split_goal_1 : operator_code_return_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold operator_code_payload_160.
  unfold operator_payload_valid_160 in PreH4.
  destruct PreH4 as [_ [_ [H | [H | [H | [H | H]]]]]].
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; reflexivity.
  - subst payload; simpl in PreH2; discriminate.
Qed.

Lemma proof_of_operator_code_return_wit_3 : operator_code_return_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold operator_code_payload_160.
  unfold operator_payload_valid_160 in PreH3.
  destruct PreH3 as [_ [_ [H | [H | [H | [H | H]]]]]].
  - subst payload; simpl in PreH1; discriminate.
  - subst payload; simpl in PreH1; discriminate.
  - subst payload; simpl in PreH1; discriminate.
  - subst payload; reflexivity.
  - subst payload; simpl in PreH1; discriminate.
Qed.

Lemma proof_of_operator_code_return_wit_4_split_goal_1 : operator_code_return_wit_4_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold operator_code_payload_160.
  unfold operator_payload_valid_160 in PreH4.
  destruct PreH4 as [_ [_ [H | [H | [H | [H | H]]]]]].
  - subst payload; simpl in PreH3; discriminate.
  - subst payload; simpl in PreH3; discriminate.
  - subst payload; reflexivity.
  - subst payload; simpl in PreH3; discriminate.
  - subst payload; simpl in PreH2; contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_4 : operator_code_return_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold operator_code_payload_160.
  unfold operator_payload_valid_160 in PreH3.
  destruct PreH3 as [_ [_ [H | [H | [H | [H | H]]]]]].
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; reflexivity.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH1; contradiction.
Qed.

Lemma proof_of_operator_code_return_wit_5_split_goal_1 : operator_code_return_wit_5_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold operator_code_payload_160.
  unfold operator_payload_valid_160 in PreH4.
  destruct PreH4 as [_ [_ [H | [H | [H | [H | H]]]]]].
  - subst payload; simpl in PreH3; discriminate.
  - subst payload; simpl in PreH3; discriminate.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH3; discriminate.
  - subst payload; reflexivity.
Qed.

Lemma proof_of_operator_code_return_wit_5 : operator_code_return_wit_5.
Proof.
  pre_process.
  entailer!.
  unfold operator_code_payload_160.
  unfold operator_payload_valid_160 in PreH3.
  destruct PreH3 as [_ [_ [H | [H | [H | [H | H]]]]]].
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; simpl in PreH1; discriminate.
  - subst payload; simpl in PreH2; discriminate.
  - subst payload; reflexivity.
Qed.

Lemma proof_of_int_pow_safety_wit_3_split_goal_1 : int_pow_safety_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  all: subst result.
  all: unfold pow_prefix_safe_160, int_range_160, Zpow_160 in *.
  all: destruct PreH5 as [_ Hsafe].
  all: assert (0 <= i + 1 <= exp_pre) by lia.
  all: pose proof (Hsafe (i + 1) H) as Hrange.
  all: replace (base_pre ^ i * base_pre) with (base_pre ^ (i + 1)) by
    (replace (i + 1) with (Z.succ i) by lia;
     rewrite Z.pow_succ_r by lia;
     ring).
  all: lia.
Qed.

Lemma proof_of_int_pow_safety_wit_3_split_goal_2 : int_pow_safety_wit_3_split_goal_2.
Proof.
  pre_process.
  entailer!.
  all: subst result.
  all: unfold pow_prefix_safe_160, int_range_160, Zpow_160 in *.
  all: destruct PreH5 as [_ Hsafe].
  all: assert (0 <= i + 1 <= exp_pre) by lia.
  all: pose proof (Hsafe (i + 1) H) as Hrange.
  all: replace (base_pre ^ i * base_pre) with (base_pre ^ (i + 1)) by
    (replace (i + 1) with (Z.succ i) by lia;
     rewrite Z.pow_succ_r by lia;
     ring).
  all: lia.
Qed.

Lemma proof_of_int_pow_safety_wit_3 : int_pow_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  all: subst result.
  all: unfold pow_prefix_safe_160, int_range_160, Zpow_160 in *.
  all: destruct PreH5 as [_ Hsafe].
  all: assert (0 <= i + 1 <= exp_pre) by lia.
  all: pose proof (Hsafe (i + 1) H) as Hrange.
  all: replace (base_pre ^ i * base_pre) with (base_pre ^ (i + 1)) by
    (replace (i + 1) with (Z.succ i) by lia;
     rewrite Z.pow_succ_r by lia;
     ring).
  all: lia.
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
  all: subst result.
  all: unfold Zpow_160.
  all: replace (base_pre ^ i * base_pre) with (base_pre ^ (i + 1)) by
    (replace (i + 1) with (Z.succ i) by lia;
     rewrite Z.pow_succ_r by lia;
     ring).
  all: reflexivity.
Qed.

Lemma proof_of_int_pow_entail_wit_2 : int_pow_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  all: subst result.
  all: unfold Zpow_160.
  all: replace (base_pre ^ i * base_pre) with (base_pre ^ (i + 1)) by
    (replace (i + 1) with (Z.succ i) by lia;
     rewrite Z.pow_succ_r by lia;
     ring).
  all: reflexivity.
Qed.

Lemma proof_of_int_pow_return_wit_1_split_goal_1 : int_pow_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  subst result.
  assert (i = exp_pre) by lia.
  subst i.
  reflexivity.
Qed.

Lemma proof_of_int_pow_return_wit_1 : int_pow_return_wit_1.
Proof.
  pre_process.
  entailer!.
  subst result.
  assert (i = exp_pre) by lia.
  subst i.
  reflexivity.
Qed.

Lemma proof_of_eval_range_safety_wit_22_split_goal_1 : eval_range_safety_wit_22_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (i = hi_pre) by lia.
  subst i retval retval_2.
  unfold eval_range_safe_160 in PreH17.
  replace (Z.to_nat (hi_pre - lo_pre + 1)) with (S (Z.to_nat (hi_pre - lo_pre))) in PreH17 by lia.
  simpl in PreH17.
  assert ((lo_pre =? hi_pre) = false) as Heq_lo_hi by (apply Z.eqb_neq; lia).
  rewrite Heq_lo_hi in PreH17.
  assert ((find_addsub_prefix_160 ops_l lo_pre hi_pre >=? 0) = true) as Hidx_nonneg.
  { apply Z.geb_le. rewrite <- PreH8. lia. }
  rewrite Hidx_nonneg in PreH17.
  destruct PreH17 as (_ & _ & _ & (_ & _ & Hrange)).
  rewrite <- PreH8 in Hrange.
  rewrite PreH1 in Hrange.
  simpl in Hrange.
  unfold int_range_160 in Hrange.
  lia.
Qed.

Lemma proof_of_eval_range_safety_wit_22_split_goal_2 : eval_range_safety_wit_22_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (i = hi_pre) by lia.
  subst i retval retval_2.
  unfold eval_range_safe_160 in PreH17.
  replace (Z.to_nat (hi_pre - lo_pre + 1)) with (S (Z.to_nat (hi_pre - lo_pre))) in PreH17 by lia.
  simpl in PreH17.
  assert ((lo_pre =? hi_pre) = false) as Heq_lo_hi by (apply Z.eqb_neq; lia).
  rewrite Heq_lo_hi in PreH17.
  assert ((find_addsub_prefix_160 ops_l lo_pre hi_pre >=? 0) = true) as Hidx_nonneg.
  { apply Z.geb_le. rewrite <- PreH8. lia. }
  rewrite Hidx_nonneg in PreH17.
  destruct PreH17 as (_ & _ & _ & (_ & _ & Hrange)).
  rewrite <- PreH8 in Hrange.
  rewrite PreH1 in Hrange.
  simpl in Hrange.
  unfold int_range_160 in Hrange.
  lia.
Qed.

Lemma proof_of_eval_range_safety_wit_22 : eval_range_safety_wit_22.
Proof.
  pre_process.
  entailer!.
  all: assert (i = hi_pre) by lia.
  all: subst i retval retval_2.
  all: unfold eval_range_safe_160 in PreH17.
  all: replace (Z.to_nat (hi_pre - lo_pre + 1)) with (S (Z.to_nat (hi_pre - lo_pre))) in PreH17 by lia.
  all: simpl in PreH17.
  all: assert ((lo_pre =? hi_pre) = false) as Heq_lo_hi by (apply Z.eqb_neq; lia).
  all: rewrite Heq_lo_hi in PreH17.
  all: assert ((find_addsub_prefix_160 ops_l lo_pre hi_pre >=? 0) = true) as Hidx_nonneg.
  all: [apply Z.geb_le; rewrite <- PreH8; lia].
  all: rewrite Hidx_nonneg in PreH17.
  all: destruct PreH17 as (_ & _ & _ & (_ & _ & Hrange)).
  all: rewrite <- PreH8 in Hrange.
  all: rewrite PreH1 in Hrange.
  all: simpl in Hrange.
  all: unfold int_range_160 in Hrange.
  all: lia.
Qed.

Lemma proof_of_eval_range_safety_wit_23_split_goal_1 : eval_range_safety_wit_23_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (i = hi_pre) by lia.
  subst i retval retval_2.
  unfold eval_range_safe_160 in PreH17.
  replace (Z.to_nat (hi_pre - lo_pre + 1)) with (S (Z.to_nat (hi_pre - lo_pre))) in PreH17 by lia.
  simpl in PreH17.
  assert ((lo_pre =? hi_pre) = false) as Heq_lo_hi by (apply Z.eqb_neq; lia).
  rewrite Heq_lo_hi in PreH17.
  assert ((find_addsub_prefix_160 ops_l lo_pre hi_pre >=? 0) = true) as Hidx_nonneg.
  { apply Z.geb_le. rewrite <- PreH8. lia. }
  rewrite Hidx_nonneg in PreH17.
  destruct PreH17 as (_ & _ & _ & (_ & _ & Hrange)).
  rewrite <- PreH8 in Hrange.
  rewrite PreH1 in Hrange.
  simpl in Hrange.
  unfold int_range_160 in Hrange.
  lia.
Qed.

Lemma proof_of_eval_range_safety_wit_23_split_goal_2 : eval_range_safety_wit_23_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (i = hi_pre) by lia.
  subst i retval retval_2.
  unfold eval_range_safe_160 in PreH17.
  replace (Z.to_nat (hi_pre - lo_pre + 1)) with (S (Z.to_nat (hi_pre - lo_pre))) in PreH17 by lia.
  simpl in PreH17.
  assert ((lo_pre =? hi_pre) = false) as Heq_lo_hi by (apply Z.eqb_neq; lia).
  rewrite Heq_lo_hi in PreH17.
  assert ((find_addsub_prefix_160 ops_l lo_pre hi_pre >=? 0) = true) as Hidx_nonneg.
  { apply Z.geb_le. rewrite <- PreH8. lia. }
  rewrite Hidx_nonneg in PreH17.
  destruct PreH17 as (_ & _ & _ & (_ & _ & Hrange)).
  rewrite <- PreH8 in Hrange.
  rewrite PreH1 in Hrange.
  simpl in Hrange.
  unfold int_range_160 in Hrange.
  lia.
Qed.

Lemma proof_of_eval_range_safety_wit_23 : eval_range_safety_wit_23.
Proof.
  pre_process.
  entailer!.
  all: assert (i = hi_pre) by lia.
  all: subst i retval retval_2.
  all: unfold eval_range_safe_160 in PreH17.
  all: replace (Z.to_nat (hi_pre - lo_pre + 1)) with (S (Z.to_nat (hi_pre - lo_pre))) in PreH17 by lia.
  all: simpl in PreH17.
  all: assert ((lo_pre =? hi_pre) = false) as Heq_lo_hi by (apply Z.eqb_neq; lia).
  all: rewrite Heq_lo_hi in PreH17.
  all: assert ((find_addsub_prefix_160 ops_l lo_pre hi_pre >=? 0) = true) as Hidx_nonneg.
  all: [apply Z.geb_le; rewrite <- PreH8; lia].
  all: rewrite Hidx_nonneg in PreH17.
  all: destruct PreH17 as (_ & _ & _ & (_ & _ & Hrange)).
  all: rewrite <- PreH8 in Hrange.
  all: rewrite PreH1 in Hrange.
  all: simpl in Hrange.
  all: unfold int_range_160 in Hrange.
  all: lia.
Qed.

Lemma proof_of_eval_range_safety_wit_45_split_goal_1 : eval_range_safety_wit_45_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_45_split_goal_2 : eval_range_safety_wit_45_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_45 : eval_range_safety_wit_45.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_46_split_goal_1 : eval_range_safety_wit_46_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_46_split_goal_2 : eval_range_safety_wit_46_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_46 : eval_range_safety_wit_46.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_1 : eval_range_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_1 : eval_range_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_2 : eval_range_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_3 : eval_range_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_4 : eval_range_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_5 : eval_range_entail_wit_2_5.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_6 : eval_range_entail_wit_2_6.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_3_split_goal_1 : eval_range_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_3 : eval_range_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_4 : eval_range_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_1 : eval_range_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_2 : eval_range_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_3 : eval_range_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_4 : eval_range_entail_wit_5_4.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_5 : eval_range_entail_wit_5_5.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_6 : eval_range_entail_wit_5_6.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_6_split_goal_1 : eval_range_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_6 : eval_range_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_7 : eval_range_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_8_1 : eval_range_entail_wit_8_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_8_2 : eval_range_entail_wit_8_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_8_3 : eval_range_entail_wit_8_3.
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

Lemma proof_of_eval_range_partial_solve_wit_6_pure_split_goal_1 : eval_range_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_6_pure : eval_range_partial_solve_wit_6_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_7_pure_split_goal_1 : eval_range_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_7_pure : eval_range_partial_solve_wit_7_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_13_pure_split_goal_1 : eval_range_partial_solve_wit_13_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_13_pure : eval_range_partial_solve_wit_13_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_14_pure_split_goal_1 : eval_range_partial_solve_wit_14_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_14_pure : eval_range_partial_solve_wit_14_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_17_pure_split_goal_1 : eval_range_partial_solve_wit_17_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_17_pure : eval_range_partial_solve_wit_17_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_18_pure_split_goal_1 : eval_range_partial_solve_wit_18_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_18_pure : eval_range_partial_solve_wit_18_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_19_pure_split_goal_1 : eval_range_partial_solve_wit_19_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_19_pure_split_goal_2 : eval_range_partial_solve_wit_19_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_19_pure_split_goal_3 : eval_range_partial_solve_wit_19_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_19_pure : eval_range_partial_solve_wit_19_pure.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_1_split_goal_1 : do_algebra_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_1 : do_algebra_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_2_split_goal_1 : do_algebra_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_spatial : do_algebra_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2 : do_algebra_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_3_split_goal_spatial : do_algebra_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3 : do_algebra_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_4_split_goal_1 : do_algebra_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_4_split_goal_spatial : do_algebra_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_4 : do_algebra_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_5_split_goal_spatial : do_algebra_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_5 : do_algebra_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_do_algebra_return_wit_1_split_goal_1 : do_algebra_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_return_wit_1 : do_algebra_return_wit_1.
Proof. Admitted. 

Lemma proof_of_do_algebra_partial_solve_wit_4_pure_split_goal_1 : do_algebra_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_4_pure_split_goal_2 : do_algebra_partial_solve_wit_4_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_4_pure_split_goal_3 : do_algebra_partial_solve_wit_4_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_4_pure : do_algebra_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_do_algebra_partial_solve_wit_5_pure_split_goal_1 : do_algebra_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_5_pure : do_algebra_partial_solve_wit_5_pure.
Proof. Admitted. 
