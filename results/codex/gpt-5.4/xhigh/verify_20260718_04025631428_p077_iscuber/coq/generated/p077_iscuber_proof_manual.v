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
From SimpleC.EE.CAV.verify_20260718_04025631428_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.verify_20260718_04025631428_p077_iscuber Require Import p077_iscuber_proof_auto.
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
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_2_split_goal_1 : iscuber_entail_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_2_split_goal_2 : iscuber_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  change INT_MAX with 2147483647.
  assert (Habs_bound : Zabs a_pre <= 2146689000).
  {
    change (Zabs a_pre) with (Z.abs a_pre).
    destruct (Z_lt_ge_dec a_pre 0).
    - rewrite Z.abs_neq by lia. lia.
    - rewrite Z.abs_eq by lia. lia.
  }
  assert (Hi_lt : i < 1290).
  {
    rewrite <- PreH2 in Habs_bound.
    nia.
  }
  nia.
Qed.

Lemma proof_of_iscuber_entail_wit_2_split_goal_3 : iscuber_entail_wit_2_split_goal_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_2 : iscuber_entail_wit_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      exact (proof_of_iscuber_entail_wit_2_split_goal_1
        a_pre i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13).
    + dump_pre_spatial.
      exact (proof_of_iscuber_entail_wit_2_split_goal_2
        a_pre i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13).
    + dump_pre_spatial.
      exact (proof_of_iscuber_entail_wit_2_split_goal_3
        a_pre i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13).
Qed.

Lemma proof_of_iscuber_return_wit_1_split_goal_1 : iscuber_return_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold problem_77_spec_z.
  split.
  - intro H.
    lia.
  - intros [x Hcube].
    destruct (Z_lt_ge_dec x 0) as [Hx_neg | Hx_nonneg].
    + assert (Habs : Zabs a_pre = (- x) * (- x) * (- x)).
      {
        rewrite Hcube.
        change (Zabs (x * x * x)) with (Z.abs (x * x * x)).
        rewrite Z.abs_neq by nia.
        nia.
      }
      assert (Hlt : - x < i).
      {
        rewrite PreH2 in PreH1.
        rewrite Habs in PreH1.
        assert (~ (i <= - x)).
        {
          intro Hle.
          assert (Hsq : i * i <= (- x) * (- x)).
          { apply Z.mul_le_mono_nonneg; nia. }
          assert (Hcube_le : (i * i) * i <= ((- x) * (- x)) * (- x)).
          { apply Z.mul_le_mono_nonneg; nia. }
          lia.
        }
        nia.
      }
      specialize (PreH11 (- x)).
      assert (((0 <= (- x)) /\ ((- x) < i))) by nia.
      specialize (PreH11 H).
      rewrite Habs in PreH11.
      lia.
    + assert (Habs : Zabs a_pre = x * x * x).
      {
        rewrite Hcube.
        change (Zabs (x * x * x)) with (Z.abs (x * x * x)).
        rewrite Z.abs_eq by nia.
        nia.
      }
      assert (Hlt : x < i).
      {
        rewrite PreH2 in PreH1.
        rewrite Habs in PreH1.
        assert (~ (i <= x)).
        {
          intro Hle.
          assert (Hsq : i * i <= x * x).
          { apply Z.mul_le_mono_nonneg; nia. }
          assert (Hcube_le : (i * i) * i <= (x * x) * x).
          { apply Z.mul_le_mono_nonneg; nia. }
          lia.
        }
        nia.
      }
      specialize (PreH11 x).
      assert (((0 <= x) /\ (x < i))) by nia.
      specialize (PreH11 H).
      rewrite Habs in PreH11.
      lia.
Qed.

Lemma proof_of_iscuber_return_wit_1 : iscuber_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    exact (proof_of_iscuber_return_wit_1_split_goal_1
      a_pre i retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11).
Qed.

Lemma proof_of_iscuber_return_wit_2_split_goal_1 : iscuber_return_wit_2_split_goal_1.
Proof.
  pre_process.
  unfold problem_77_spec_z.
  split.
  - intro Hnz.
    destruct (Z_lt_ge_dec a_pre 0) as [Ha_neg | Ha_nonneg].
    + exists (- i).
      change (Zabs a_pre) with (Z.abs a_pre) in PreH2.
      rewrite Z.abs_neq in PreH2 by lia.
      nia.
    + exists i.
      change (Zabs a_pre) with (Z.abs a_pre) in PreH2.
      rewrite Z.abs_eq in PreH2 by lia.
      nia.
  - intros Hcube.
    lia.
Qed.

Lemma proof_of_iscuber_return_wit_2 : iscuber_return_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    exact (proof_of_iscuber_return_wit_2_split_goal_1
      a_pre i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13).
Qed.
