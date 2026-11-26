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
From SimpleC.EE.CAV.verify_20260718_06100011468_p151_double_the_difference
  Require Import p151_double_the_difference_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260718_06100011468_p151_double_the_difference.deps
  Require Import p151_double_the_difference.
Local Open Scope sac.

Lemma proof_of_double_the_difference_entail_wit_1_split_goal_1 :
  double_the_difference_entail_wit_1_split_goal_1.
Proof.
  unfold double_the_difference_entail_wit_1_split_goal_1.
  intros.
  change (0 = sum_contributions_151 (firstn (Z.to_nat 0) input)).
  cbn [Z.to_nat firstn sum_contributions_151].
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1_split_goal_1 :
  double_the_difference_entail_wit_2_1_split_goal_1.
Proof.
  unfold double_the_difference_entail_wit_2_1_split_goal_1.
  intros.
  assert (Hlt_nat : (Z.to_nat i < length input)%nat).
  {
    rewrite Zlength_correct in PreH6.
    lia.
  }
  assert (Hnth_nat :
    forall (l : list Z) (n : nat),
      (n < length l)%nat ->
      nth n l 0 = Znth (Z.of_nat n) l 0).
  {
    intros l.
    induction l as [|a l IH]; intros [|n] Hlt; simpl in *; try lia.
    - rewrite Znth0_cons. reflexivity.
    - rewrite Znth_cons by lia.
      replace (Z.pos (Pos.of_succ_nat n) - 1) with (Z.of_nat n) by lia.
      rewrite IH by lia.
      reflexivity.
  }
  pose proof (Hnth_nat input (Z.to_nat i) Hlt_nat) as Hnth.
  replace (Z.of_nat (Z.to_nat i)) with i in Hnth by lia.
  assert (Hstep_nat :
    forall (l : list Z) (n : nat),
      (n < length l)%nat ->
      sum_contributions_151 (firstn (S n) l) =
        sum_contributions_151 (firstn n l) + contribution_151_z (nth n l 0)).
  {
    intros l.
    induction l as [|x xs IH]; intros [|n] Hlt.
    - inversion Hlt.
    - inversion Hlt.
    - simpl. rewrite Z.add_0_r. reflexivity.
    - simpl in Hlt.
      simpl.
      replace
        (sum_contributions_151
           match xs with
           | nil => nil
           | a :: l => a :: firstn n l
           end)
        with (sum_contributions_151 (firstn (S n) xs)).
      2:{
        destruct xs as [|a l].
        - reflexivity.
        - reflexivity.
      }
      apply Nat.succ_lt_mono in Hlt.
      rewrite IH by exact Hlt.
      lia.
  }
  pose proof (Hstep_nat input (Z.to_nat i) Hlt_nat) as Hstep.
  unfold problem_151_prefix_z.
  unfold problem_151_prefix_z in PreH10.
  rewrite PreH10.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite Hstep.
  rewrite Hnth.
  unfold contribution_151_z.
  assert (Hltb : (0 <? Znth i input 0) = true).
  {
    apply Z.ltb_lt.
    lia.
  }
  rewrite Hltb.
  simpl.
  assert (Hodd : Z.odd (Znth i input 0) = true).
  {
    destruct (Z.odd (Znth i input 0)) eqn:Hzodd; [reflexivity|].
    assert (Heven : Z.even (Znth i input 0) = true).
    {
      rewrite <- Z.negb_odd.
      rewrite Hzodd.
      reflexivity.
    }
    apply (proj1 (Z.even_spec _)) in Heven.
    unfold Z.Even in Heven.
    destruct Heven as [k Hk].
    exfalso.
    apply PreH1.
    rewrite Z.rem_mod by lia.
    rewrite Z.sgn_pos by lia.
    rewrite Z.abs_eq by lia.
    change (Z.abs 2) with 2.
    rewrite Z.mul_1_l.
    rewrite Hk.
    replace (2 * k) with (k * 2) by ring.
    exact (Z_mod_mult k 2).
  }
  rewrite Hodd.
  lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_2_split_goal_1 :
  double_the_difference_entail_wit_2_2_split_goal_1.
Proof.
  unfold double_the_difference_entail_wit_2_2_split_goal_1.
  intros.
  assert (Hlt_nat : (Z.to_nat i < length input)%nat).
  {
    rewrite Zlength_correct in PreH5.
    lia.
  }
  assert (Hnth_nat :
    forall (l : list Z) (n : nat),
      (n < length l)%nat ->
      nth n l 0 = Znth (Z.of_nat n) l 0).
  {
    intros l.
    induction l as [|a l IH]; intros [|n] Hlt; simpl in *; try lia.
    - rewrite Znth0_cons. reflexivity.
    - rewrite Znth_cons by lia.
      replace (Z.pos (Pos.of_succ_nat n) - 1) with (Z.of_nat n) by lia.
      rewrite IH by lia.
      reflexivity.
  }
  pose proof (Hnth_nat input (Z.to_nat i) Hlt_nat) as Hnth.
  replace (Z.of_nat (Z.to_nat i)) with i in Hnth by lia.
  assert (Hstep_nat :
    forall (l : list Z) (n : nat),
      (n < length l)%nat ->
      sum_contributions_151 (firstn (S n) l) =
        sum_contributions_151 (firstn n l) + contribution_151_z (nth n l 0)).
  {
    intros l.
    induction l as [|x xs IH]; intros [|n] Hlt.
    - inversion Hlt.
    - inversion Hlt.
    - simpl. rewrite Z.add_0_r. reflexivity.
    - simpl in Hlt.
      simpl.
      replace
        (sum_contributions_151
           match xs with
           | nil => nil
           | a :: l => a :: firstn n l
           end)
        with (sum_contributions_151 (firstn (S n) xs)).
      2:{
        destruct xs as [|a l].
        - reflexivity.
        - reflexivity.
      }
      apply Nat.succ_lt_mono in Hlt.
      rewrite IH by exact Hlt.
      lia.
  }
  pose proof (Hstep_nat input (Z.to_nat i) Hlt_nat) as Hstep.
  unfold problem_151_prefix_z.
  unfold problem_151_prefix_z in PreH9.
  rewrite PreH9.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite Hstep.
  rewrite Hnth.
  unfold contribution_151_z.
  assert (Hltb : (0 <? Znth i input 0) = false).
  {
    apply Z.ltb_ge.
    lia.
  }
  rewrite Hltb.
  simpl.
  lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_3_split_goal_1 :
  double_the_difference_entail_wit_2_3_split_goal_1.
Proof.
  unfold double_the_difference_entail_wit_2_3_split_goal_1.
  intros.
  assert (Hlt_nat : (Z.to_nat i < length input)%nat).
  {
    rewrite Zlength_correct in PreH6.
    lia.
  }
  assert (Hnth_nat :
    forall (l : list Z) (n : nat),
      (n < length l)%nat ->
      nth n l 0 = Znth (Z.of_nat n) l 0).
  {
    intros l.
    induction l as [|a l IH]; intros [|n] Hlt; simpl in *; try lia.
    - rewrite Znth0_cons. reflexivity.
    - rewrite Znth_cons by lia.
      replace (Z.pos (Pos.of_succ_nat n) - 1) with (Z.of_nat n) by lia.
      rewrite IH by lia.
      reflexivity.
  }
  pose proof (Hnth_nat input (Z.to_nat i) Hlt_nat) as Hnth.
  replace (Z.of_nat (Z.to_nat i)) with i in Hnth by lia.
  assert (Hstep_nat :
    forall (l : list Z) (n : nat),
      (n < length l)%nat ->
      sum_contributions_151 (firstn (S n) l) =
        sum_contributions_151 (firstn n l) + contribution_151_z (nth n l 0)).
  {
    intros l.
    induction l as [|x xs IH]; intros [|n] Hlt.
    - inversion Hlt.
    - inversion Hlt.
    - simpl. rewrite Z.add_0_r. reflexivity.
    - simpl in Hlt.
      simpl.
      replace
        (sum_contributions_151
           match xs with
           | nil => nil
           | a :: l => a :: firstn n l
           end)
        with (sum_contributions_151 (firstn (S n) xs)).
      2:{
        destruct xs as [|a l].
        - reflexivity.
        - reflexivity.
      }
      apply Nat.succ_lt_mono in Hlt.
      rewrite IH by exact Hlt.
      lia.
  }
  pose proof (Hstep_nat input (Z.to_nat i) Hlt_nat) as Hstep.
  unfold problem_151_prefix_z.
  unfold problem_151_prefix_z in PreH10.
  rewrite PreH10.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite Hstep.
  rewrite Hnth.
  unfold contribution_151_z.
  assert (Hltb : (0 <? Znth i input 0) = true).
  {
    apply Z.ltb_lt.
    lia.
  }
  rewrite Hltb.
  simpl.
  assert (Hodd_false : Z.odd (Znth i input 0) = false).
  {
    destruct (Z.odd (Znth i input 0)) eqn:Hzodd; [|reflexivity].
    apply (proj1 (Z.odd_spec _)) in Hzodd.
    unfold Z.Odd in Hzodd.
    destruct Hzodd as [k Hk].
    rewrite Z.rem_mod in PreH1 by lia.
    rewrite Z.sgn_pos in PreH1 by lia.
    rewrite Z.abs_eq in PreH1 by lia.
    change (Z.abs 2) with 2 in PreH1.
    rewrite Z.mul_1_l in PreH1.
    rewrite Hk in PreH1.
    rewrite Z.add_mod in PreH1 by lia.
    replace ((2 * k) mod 2) with 0 in PreH1.
    2:{
      replace (2 * k) with (k * 2) by ring.
      symmetry.
      exact (Z_mod_mult k 2).
    }
    replace (1 mod 2) with 1 in PreH1.
    2:{
      symmetry.
      apply Z.mod_small.
      lia.
    }
    replace ((0 + 1) mod 2) with 1 in PreH1.
    2:{
      symmetry.
      apply Z.mod_small.
      lia.
    }
    discriminate.
  }
  rewrite Hodd_false.
  lia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_7_split_goal_1 :
  double_the_difference_safety_wit_7_split_goal_1.
Proof.
  pre_process.
  intros m Hm.
  simpl.
  assert (Hnext : problem_151_prefix_z input (i + 1)
    (sum + Znth i input 0 * Znth i input 0)).
  {
    pose proof (proof_of_double_the_difference_entail_wit_2_1_split_goal_1
      lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
      PreH9 PreH10) as Hnext.
    exact Hnext.
  }
  destruct PreH7 as [_ Hbounds].
  unfold problem_151_prefix_z in Hnext.
  rewrite Hnext.
  apply Hbounds.
  rewrite Zlength_correct in PreH6.
  lia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_7_split_goal_2 :
  double_the_difference_safety_wit_7_split_goal_2.
Proof.
  pre_process.
  intros m Hm.
  simpl.
  assert (Hnext : problem_151_prefix_z input (i + 1)
    (sum + Znth i input 0 * Znth i input 0)).
  {
    pose proof (proof_of_double_the_difference_entail_wit_2_1_split_goal_1
      lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
      PreH9 PreH10) as Hnext.
    exact Hnext.
  }
  destruct PreH7 as [_ Hbounds].
  unfold problem_151_prefix_z in Hnext.
  rewrite Hnext.
  specialize (Hbounds (i + 1)).
  rewrite Zlength_correct in PreH6.
  assert (0 <= i + 1 <= Z.of_nat (length input)) by lia.
  specialize (Hbounds H).
  destruct Hbounds as [Hlo Hhi].
  assert (Hintmin : INT_MIN <= 0) by lia.
  eapply Z.le_trans.
  - exact Hintmin.
  - exact Hlo.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8_split_goal_1 :
  double_the_difference_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  intros m Hm.
  simpl.
  assert (Hsum : 0 <= sum <= 2147483647).
  {
    destruct PreH7 as [_ Hbounds].
    unfold problem_151_prefix_z in PreH10.
    rewrite PreH10.
    apply Hbounds.
    rewrite Zlength_correct in PreH6.
    lia.
  }
  assert (Hnext : 0 <= sum + Znth i input 0 * Znth i input 0 <= 2147483647).
  {
    pose proof PreH7 as Hpre.
    destruct Hpre as [_ Hbounds].
    pose proof (proof_of_double_the_difference_entail_wit_2_1_split_goal_1
      lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
      PreH9 PreH10) as Hprefix.
    unfold problem_151_prefix_z in Hprefix.
    rewrite Hprefix.
    apply Hbounds.
    rewrite Zlength_correct in PreH6.
    lia.
  }
  destruct Hsum as [Hsum_lo Hsum_hi].
  destruct Hnext as [Hnext_lo Hnext_hi].
  change (Znth i input 0 * Znth i input 0 <= 2147483647).
  lia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8_split_goal_2 :
  double_the_difference_safety_wit_8_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_return_wit_1_split_goal_1 :
  double_the_difference_return_wit_1_split_goal_1.
Proof.
  unfold double_the_difference_return_wit_1_split_goal_1.
  intros.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  unfold problem_151_spec_z.
  unfold problem_151_prefix_z in PreH8.
  rewrite PreH8.
  rewrite firstn_all2 by (rewrite Zlength_correct in PreH4; lia).
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_safety_wit_7 : double_the_difference_safety_wit_7.
Proof.
  left.
  pre_process.
  split_pures.
  - intros m Hm.
    simpl.
    assert (Hnext : problem_151_prefix_z input (i + 1)
      (sum + Znth i input 0 * Znth i input 0)).
    {
      pose proof (proof_of_double_the_difference_entail_wit_2_1_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
        PreH8 PreH9 PreH10) as Hnext.
      exact Hnext.
    }
    destruct PreH7 as [_ Hbounds].
    unfold problem_151_prefix_z in Hnext.
    rewrite Hnext.
    apply Hbounds.
    rewrite Zlength_correct in PreH6.
    lia.
  - intros m Hm.
    simpl.
    assert (Hnext : problem_151_prefix_z input (i + 1)
      (sum + Znth i input 0 * Znth i input 0)).
    {
      pose proof (proof_of_double_the_difference_entail_wit_2_1_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
        PreH8 PreH9 PreH10) as Hnext.
      exact Hnext.
    }
    destruct PreH7 as [_ Hbounds].
    unfold problem_151_prefix_z in Hnext.
    rewrite Hnext.
    specialize (Hbounds (i + 1)).
    rewrite Zlength_correct in PreH6.
    assert (0 <= i + 1 <= Z.of_nat (length input)) by lia.
    specialize (Hbounds H).
    destruct Hbounds as [Hlo Hhi].
    assert (Hintmin : INT_MIN <= 0) by lia.
    eapply Z.le_trans.
    + exact Hintmin.
    + exact Hlo.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  left.
  pre_process.
  split_pures.
  - intros m Hm.
    simpl.
    assert (Hsum : 0 <= sum <= 2147483647).
    {
      destruct PreH7 as [_ Hbounds].
      unfold problem_151_prefix_z in PreH10.
      rewrite PreH10.
      apply Hbounds.
      rewrite Zlength_correct in PreH6.
      lia.
    }
    assert (Hnext : 0 <= sum + Znth i input 0 * Znth i input 0 <= 2147483647).
    {
      pose proof PreH7 as Hpre.
      destruct Hpre as [_ Hbounds].
      pose proof (proof_of_double_the_difference_entail_wit_2_1_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
        PreH8 PreH9 PreH10) as Hprefix.
      unfold problem_151_prefix_z in Hprefix.
      rewrite Hprefix.
      apply Hbounds.
      rewrite Zlength_correct in PreH6.
      lia.
    }
    destruct Hsum as [Hsum_lo Hsum_hi].
    destruct Hnext as [Hnext_lo Hnext_hi].
    change (Znth i input 0 * Znth i input 0 <= 2147483647).
    lia.
  - intros m Hm.
    simpl.
    assert (Hintmin : INT_MIN <= 0) by lia.
    assert (Hsq_nonneg : 0 <= Znth i input 0 * Znth i input 0) by nia.
    eapply Z.le_trans.
    + exact Hintmin.
    + exact Hsq_nonneg.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  left.
  intros.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact (proof_of_double_the_difference_entail_wit_1_split_goal_1
        lst_size_pre input PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1 : double_the_difference_entail_wit_2_1.
Proof.
  left.
  intros.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact (proof_of_double_the_difference_entail_wit_2_1_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
        PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_2 : double_the_difference_entail_wit_2_2.
Proof.
  left.
  intros.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact (proof_of_double_the_difference_entail_wit_2_2_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
        PreH8 PreH9).
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_3 : double_the_difference_entail_wit_2_3.
Proof.
  left.
  intros.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact (proof_of_double_the_difference_entail_wit_2_3_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
        PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_double_the_difference_return_wit_1 : double_the_difference_return_wit_1.
Proof.
  left.
  intros.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - dump_pre_spatial. exact (proof_of_double_the_difference_return_wit_1_split_goal_1
      lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
      PreH8).
Qed.
