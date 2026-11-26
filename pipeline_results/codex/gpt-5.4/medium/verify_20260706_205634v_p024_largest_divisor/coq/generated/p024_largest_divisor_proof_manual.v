Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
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
From SimpleC.EE.CAV.verify_20260706_205634v_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260706_205634v_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p024_largest_divisor_safety_wit_6_split_goal_1 : p024_largest_divisor_safety_wit_6_split_goal_1.
Proof.
  pre_process.
  prop_apply (store_int_range (&("i")) i).
  Intros.
  rename H into Hi_range.
  prop_apply (store_int_range (&("n")) n_pre).
  Intros.
  rename H into Hn_range.
  change Int.min_signed with (-2147483648) in Hi_range.
  change Int.max_signed with 2147483647 in Hi_range.
  change Int.min_signed with (-2147483648) in Hn_range.
  change Int.max_signed with 2147483647 in Hn_range.
  entailer!.
  pose proof (Z_mult_quot_le n_pre i) as Hquot.
  assert (Hquot_bounds : 0 <= i * (n_pre ÷ i) <= n_pre) by (apply Hquot; lia).
  assert (Hsq_step : i * i <= i * (n_pre ÷ i)).
  { apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hsq : i * i <= n_pre) by lia.
  assert (Hi_bound : i <= 2147483646).
  {
    destruct (Z_le_gt_dec i 2147483646) as [Hle | Hgt].
    - exact Hle.
    - assert (Hi_ge : 2147483647 <= i) by lia.
      assert (2147483647 * 2147483647 <= i * i).
      { apply Z.mul_le_mono_nonneg; lia. }
      lia.
  }
  lia.
Qed.

Lemma proof_of_p024_largest_divisor_safety_wit_6_split_goal_2 : p024_largest_divisor_safety_wit_6_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p024_largest_divisor_safety_wit_6 : p024_largest_divisor_safety_wit_6.
Proof.
  left.
  intros.
  apply _derivable1_andp_intros.
  - apply proof_of_p024_largest_divisor_safety_wit_6_split_goal_1; auto.
  - apply proof_of_p024_largest_divisor_safety_wit_6_split_goal_2; auto.
Qed.

Lemma proof_of_p024_largest_divisor_return_wit_1 : p024_largest_divisor_return_wit_1.
Proof.
  left.
  pre_process.
  Exists n_pre.
  entailer!.
  intros d [[Hd1 Hdlt] [k2 Hdiv]].
  assert (Hd_or : d = 1 \/ 2 <= d) by lia.
  destruct Hd_or as [-> | Hd2].
  - lia.
  - assert (Hk2_ge_2 : 2 <= k2) by nia.
    assert (Hlt_or : d < i \/ i <= d) by lia.
    destruct Hlt_or as [Hdi | Hid].
    + exfalso.
      apply (PreH4 d).
      split; [lia | exact Hdi].
      exists k2.
      exact Hdiv.
    + assert (Hk2_le_div : k2 <= n_pre ÷ i).
      {
        apply Zquot_le_lower_bound.
        - lia.
        - rewrite Hdiv.
          nia.
      }
      assert (Hk2_lt_i : k2 < i) by lia.
      exfalso.
      apply (PreH4 k2).
      split; [exact Hk2_ge_2 | exact Hk2_lt_i].
      exists d.
      nia.
Qed.

Lemma proof_of_p024_largest_divisor_return_wit_2 : p024_largest_divisor_return_wit_2.
Proof.
  left.
  pre_process.
  Exists i.
  entailer!.
  - intros d [[Hd1 Hdlt] [k2 Hdiv]].
    assert (Hd_or : d = 1 \/ 2 <= d) by lia.
    destruct Hd_or as [-> | Hd2].
    + assert (Hi_pos : 0 < i) by lia.
      assert (Hq_nonneg : 0 <= n_pre ÷ i) by (apply Z.quot_pos; lia).
      lia.
    + assert (Hk2_ge_2 : 2 <= k2) by nia.
      assert (Hgt_or : d <= n_pre ÷ i \/ n_pre ÷ i < d) by lia.
      destruct Hgt_or as [Hdone | Hdgt].
      * exact Hdone.
      * assert (Hdiv_i : n_pre = (n_pre ÷ i) * i).
        {
          rewrite Z.mul_comm.
          apply (proj2 (Z_quot_exact_full n_pre i)).
          exact PreH1.
        }
        assert (Hk2_lt_i : k2 < i) by nia.
        exfalso.
        apply (PreH5 k2).
        split; [exact Hk2_ge_2 | exact Hk2_lt_i].
        exists d.
        nia.
  - rewrite Z.mul_comm.
    apply (proj2 (Z_quot_exact_full n_pre i)).
    exact PreH1.
  - apply Zquot_lt_upper_bound.
    + lia.
    + lia.
    + nia.
Qed.
