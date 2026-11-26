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
From SimpleC.EE.CAV.verify_20260717_2119184996_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.verify_20260717_2119184996_p077_iscuber Require Import p077_iscuber_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p077_iscuber.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply Z.abs_eq; nia.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  apply Z.abs_eq; nia.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply Z.abs_neq; nia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  apply Z.abs_neq; nia.
Qed.

Lemma proof_of_iscuber_safety_wit_2_split_goal_1 : iscuber_safety_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  (* We need to prove i*i*i <= INT_MAX given ai = Zabs a_pre, 0 <= i, etc.
     Without a bound on i, this is not directly provable. *)
Abort.

Lemma proof_of_iscuber_safety_wit_2_split_goal_2 : iscuber_safety_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (0 <= (i * i) * i) by (apply Z.mul_nonneg_nonneg; auto; apply Z.mul_nonneg_nonneg; auto; nia).
  unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_safety_wit_2 : iscuber_safety_wit_2.
Proof.
  left.
  pre_process.
  split_pures.
  - entailer!. Abort.
  - entailer!. Abort.
Admitted.

Lemma proof_of_iscuber_safety_wit_3_split_goal_1 : iscuber_safety_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
Abort.

Lemma proof_of_iscuber_safety_wit_3_split_goal_2 : iscuber_safety_wit_3_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (0 <= i * i) by (apply Z.mul_nonneg_nonneg; auto; nia).
  unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_safety_wit_3 : iscuber_safety_wit_3.
Proof.
  left.
  pre_process.
  split_pures.
  - entailer!. Abort.
  - entailer!.
    assert (0 <= i * i) by (apply Z.mul_nonneg_nonneg; auto; nia).
    unfold INT_MIN; nia.
Admitted.

Lemma proof_of_iscuber_safety_wit_4_split_goal_1 : iscuber_safety_wit_4_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (i * i * i <= Zabs a_pre) by nia.
  assert (Zabs a_pre <= 2146689000).
  {
    nia.
  }
  assert (INT_MAX = 2147483647) by reflexivity.
  nia.
Qed.

Lemma proof_of_iscuber_safety_wit_4_split_goal_2 : iscuber_safety_wit_4_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (0 <= (i * i) * i) by (apply Z.mul_nonneg_nonneg; auto; apply Z.mul_nonneg_nonneg; auto; nia).
  unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_safety_wit_4 : iscuber_safety_wit_4.
Proof.
  left.
  pre_process.
  split_pures.
  - entailer!.
    assert (i * i * i <= Zabs a_pre) by nia.
    assert (Zabs a_pre <= 2146689000).
    { nia. }
    assert (INT_MAX = 2147483647) by reflexivity.
    nia.
  - entailer!.
    assert (0 <= (i * i) * i) by (apply Z.mul_nonneg_nonneg; auto; apply Z.mul_nonneg_nonneg; auto; nia).
    unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_safety_wit_5_split_goal_1 : iscuber_safety_wit_5_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (i * i * i <= Zabs a_pre) by nia.
  assert (i * i <= i * i * i \/ i = 0).
  {
    destruct (Z.eq_dec i 0); [right; auto|].
    left. assert (i >= 1) by nia. nia.
  }
  destruct H0.
  - assert (Zabs a_pre <= 2146689000) by nia.
    assert (INT_MAX = 2147483647) by reflexivity.
    nia.
  - subst i. simpl.
    assert (INT_MAX = 2147483647) by reflexivity.
    nia.
Qed.

Lemma proof_of_iscuber_safety_wit_5_split_goal_2 : iscuber_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (0 <= i * i) by (apply Z.mul_nonneg_nonneg; auto; nia).
  unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_safety_wit_5 : iscuber_safety_wit_5.
Proof.
  left.
  pre_process.
  split_pures.
  - entailer!.
    assert (i * i * i <= Zabs a_pre) by nia.
    assert (i * i <= i * i * i \/ i = 0).
    {
      destruct (Z.eq_dec i 0); [right; auto|].
      left. assert (i >= 1) by nia. nia.
    }
    destruct H0.
    + assert (Zabs a_pre <= 2146689000) by nia.
      assert (INT_MAX = 2147483647) by reflexivity.
      nia.
    + subst i. simpl.
      assert (INT_MAX = 2147483647) by reflexivity.
      nia.
  - entailer!.
    assert (0 <= i * i) by (apply Z.mul_nonneg_nonneg; auto; nia).
    unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_safety_wit_8_split_goal_1 : iscuber_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (i * i * i <= Zabs a_pre) by nia.
  assert (i * i * i <> Zabs a_pre) by nia.
  assert (i * i * i < Zabs a_pre) by nia.
  assert (i + 1 <= 1291).
  {
    assert (Zabs a_pre <= 2146689000) by nia.
    assert (i * i * i < 2146689000) by nia.
    assert (1290 * 1290 * 1290 = 2146689000) by reflexivity.
    assert (i < 1290) by nia.
    nia.
  }
  assert (INT_MAX = 2147483647) by reflexivity.
  nia.
Qed.

Lemma proof_of_iscuber_safety_wit_8_split_goal_2 : iscuber_safety_wit_8_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (0 <= i + 1) by nia.
  unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_safety_wit_8 : iscuber_safety_wit_8.
Proof.
  left.
  pre_process.
  split_pures.
  - entailer!.
    assert (i * i * i <= Zabs a_pre) by nia.
    assert (i * i * i <> Zabs a_pre) by nia.
    assert (i * i * i < Zabs a_pre) by nia.
    assert (i + 1 <= 1291).
    {
      assert (Zabs a_pre <= 2146689000) by nia.
      assert (i * i * i < 2146689000) by nia.
      assert (1290 * 1290 * 1290 = 2146689000) by reflexivity.
      assert (i < 1290) by nia.
      nia.
    }
    assert (INT_MAX = 2147483647) by reflexivity.
    nia.
  - entailer!.
    assert (0 <= i + 1) by nia.
    unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_entail_wit_2_split_goal_1 : iscuber_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  split.
  - change (0 * 0 * 0) with 0.
    intro Hcontra.
    assert (Zabs a_pre = 0) by (apply Z.abs_eq_0; auto).
    assert (i * i * i <= Zabs a_pre) by nia.
    assert (i * i * i <> Zabs a_pre) by nia.
    nia.
  - replace ((i + 1) - 1) with i by nia.
    auto.
Qed.

Lemma proof_of_iscuber_entail_wit_2 : iscuber_entail_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  split; [| auto].
  split.
  - change (0 * 0 * 0) with 0.
    intro Hcontra.
    assert (Zabs a_pre = 0) by (apply Z.abs_eq_0; auto).
    assert (i * i * i <= Zabs a_pre) by nia.
    assert (i * i * i <> Zabs a_pre) by nia.
    nia.
  - replace ((i + 1) - 1) with i by nia.
    auto.
Qed.

Lemma proof_of_iscuber_return_wit_1_split_goal_1 : iscuber_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_77_spec_z.
  split.
  - intros Hneq.
    assert (0 <> 0) by (apply Hneq; reflexivity).
    contradiction.
  - intros [x Hcube].
    assert (i * i * i > Zabs a_pre) by nia.
    assert (Zabs a_pre = Zabs (x * x * x)) by (rewrite Hcube; auto).
    rewrite H0 in H.
    assert (Zabs (x * x * x) = Zabs x * Zabs x * Zabs x) by (rewrite !Z.abs_mul; auto).
    rewrite H1 in H.
    set (t := Zabs x) in *.
    assert (0 <= t) by apply Z.abs_nonneg.
    assert (i * i * i > t * t * t) by auto.
    assert (forall j, 0 <= j < i -> j * j * j <> Zabs a_pre) by auto.
    assert (t * t * t = Zabs a_pre).
    { rewrite Hcube. rewrite H1. auto. }
    rewrite H3 in H2.
    assert (t < i \/ t >= i) by nia.
    destruct H4.
    + apply (H2 t). nia.
    + assert (t * t * t >= i * i * i) by nia.
      nia.
Qed.

Lemma proof_of_iscuber_return_wit_1 : iscuber_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_77_spec_z.
  split.
  - intros Hneq.
    assert (0 <> 0) by (apply Hneq; reflexivity).
    contradiction.
  - intros [x Hcube].
    assert (i * i * i > Zabs a_pre) by nia.
    assert (Zabs a_pre = Zabs (x * x * x)) by (rewrite Hcube; auto).
    rewrite H0 in H.
    assert (Zabs (x * x * x) = Zabs x * Zabs x * Zabs x) by (rewrite !Z.abs_mul; auto).
    rewrite H1 in H.
    set (t := Zabs x) in *.
    assert (0 <= t) by apply Z.abs_nonneg.
    assert (i * i * i > t * t * t) by auto.
    assert (forall j, 0 <= j < i -> j * j * j <> Zabs a_pre) by auto.
    assert (t * t * t = Zabs a_pre).
    { rewrite Hcube. rewrite H1. auto. }
    rewrite H3 in H2.
    assert (t < i \/ t >= i) by nia.
    destruct H4.
    + apply (H2 t). nia.
    + assert (t * t * t >= i * i * i) by nia.
      nia.
Qed.

Lemma proof_of_iscuber_return_wit_2_split_goal_1 : iscuber_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_77_spec_z.
  split.
  - intros Hneq.
    assert (1 <> 0) by lia.
    auto.
  - intros.
    exists i.
    assert (i * i * i = Zabs a_pre) by nia.
    rewrite H0.
    rewrite Z.abs_eq.
    + auto.
    + apply Z.abs_nonneg.
    + assert (0 <= i) by nia.
      assert (0 <= i * i) by nia.
      nia.
Qed.

Lemma proof_of_iscuber_return_wit_2 : iscuber_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_77_spec_z.
  split.
  - intros Hneq.
    assert (1 <> 0) by lia.
    auto.
  - intros.
    exists i.
    assert (i * i * i = Zabs a_pre) by nia.
    rewrite H0.
    rewrite Z.abs_eq.
    + auto.
    + apply Z.abs_nonneg.
    + assert (0 <= i) by nia.
      assert (0 <= i * i) by nia.
      nia.
Qed.

Lemma proof_of_iscuber_partial_solve_wit_1_pure_split_goal_1 : iscuber_partial_solve_wit_1_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_partial_solve_wit_1_pure : iscuber_partial_solve_wit_1_pure.
Proof.
  right.
  pre_process.
  entailer!.
  unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_partial_solve_wit_2_pure_split_goal_1 : iscuber_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold INT_MIN; nia.
Qed.

Lemma proof_of_iscuber_partial_solve_wit_2_pure : iscuber_partial_solve_wit_2_pure.
Proof.
  right.
  pre_process.
  entailer!.
  unfold INT_MIN; nia.
Qed.