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
From SimpleC.EE.CAV.verify_20260717_01361612240_p151_double_the_difference Require Import p151_double_the_difference_goal.
From SimpleC.EE.CAV.verify_20260717_01361612240_p151_double_the_difference Require Import p151_double_the_difference_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p151_double_the_difference.
Local Open Scope sac.

Lemma proof_of_double_the_difference_safety_wit_7 : double_the_difference_safety_wit_7.
Proof.
  pre_process.
  assert (Hprefix : forall (l : list Z) (n : nat),
    (n < length l)%nat ->
    sum_contributions_151 (firstn (S n) l) =
    sum_contributions_151 (firstn n l) + contribution_151_z (nth n l 0)).
  {
    induction l as [|a tl IH]; intros n Hn.
    - simpl in Hn. lia.
    - destruct n as [|n].
      + simpl. lia.
      + simpl.
        replace (sum_contributions_151 match tl with | nil => nil | a0 :: l => a0 :: firstn n l end)
          with (sum_contributions_151 (firstn (S n) tl)) by (destruct tl; reflexivity).
        rewrite IH by (simpl in Hn; lia). lia.
  }
  assert (Hilen : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnext : sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) = sum + x * x).
  {
    unfold problem_151_prefix_z in PreH10.
    rewrite PreH10.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2:{ rewrite Z2Nat.inj_add by lia. simpl. lia. }
    rewrite Hprefix by exact Hilen.
    unfold Znth in PreH9.
    rewrite <- PreH9.
    unfold contribution_151_z.
    destruct (0 <? x) eqn:Hpos.
    2:{ apply Z.ltb_ge in Hpos. lia. }
    rewrite Z.rem_mod_nonneg in PreH1 by lia.
    rewrite Zmod_odd in PreH1.
    destruct (Z.odd x) eqn:Hodd; simpl; [lia | exfalso; lia].
  }
  pose proof PreH6 as Hpre_bounds.
  destruct Hpre_bounds as [_ Hbounds].
  pose proof (Hbounds (i + 1) ltac:(split; lia)) as [_ Hupper].
  rewrite Hnext in Hupper.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  pre_process.
  assert (Hprefix : forall (l : list Z) (n : nat),
    (n < length l)%nat ->
    sum_contributions_151 (firstn (S n) l) =
    sum_contributions_151 (firstn n l) + contribution_151_z (nth n l 0)).
  {
    induction l as [|a tl IH]; intros n Hn.
    - simpl in Hn. lia.
    - destruct n as [|n].
      + simpl. lia.
      + simpl.
        replace (sum_contributions_151 match tl with | nil => nil | a0 :: l => a0 :: firstn n l end)
          with (sum_contributions_151 (firstn (S n) tl)) by (destruct tl; reflexivity).
        rewrite IH by (simpl in Hn; lia). lia.
  }
  assert (Hilen : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnext : sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) = sum + x * x).
  {
    unfold problem_151_prefix_z in PreH10.
    rewrite PreH10.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2:{ rewrite Z2Nat.inj_add by lia. simpl. lia. }
    rewrite Hprefix by exact Hilen.
    unfold Znth in PreH9.
    rewrite <- PreH9.
    unfold contribution_151_z.
    destruct (0 <? x) eqn:Hpos.
    2:{ apply Z.ltb_ge in Hpos. lia. }
    rewrite Z.rem_mod_nonneg in PreH1 by lia.
    rewrite Zmod_odd in PreH1.
    destruct (Z.odd x) eqn:Hodd; simpl; [lia | exfalso; lia].
  }
  destruct PreH6 as [_ Hbounds].
  pose proof (Hbounds (i + 1) ltac:(split; lia)) as [_ Hupper].
  rewrite Hnext in Hupper.
  split_pures.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_1 : double_the_difference_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hprefix : forall (l : list Z) (n : nat),
    (n < length l)%nat ->
    sum_contributions_151 (firstn (S n) l) =
    sum_contributions_151 (firstn n l) + contribution_151_z (nth n l 0)).
  {
    induction l as [|a tl IH]; intros n Hn.
    - simpl in Hn. lia.
    - destruct n as [|n].
      + simpl. lia.
      + simpl.
        replace (sum_contributions_151 match tl with | nil => nil | a0 :: l => a0 :: firstn n l end)
          with (sum_contributions_151 (firstn (S n) tl)) by (destruct tl; reflexivity).
        rewrite IH by (simpl in Hn; lia). lia.
  }
  assert (Hilen : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnext : problem_151_prefix_z input (i + 1) sum).
  {
    unfold problem_151_prefix_z in *.
    rewrite PreH10.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2:{ rewrite Z2Nat.inj_add by lia. simpl. lia. }
    rewrite Hprefix by exact Hilen.
    unfold Znth in PreH9.
    rewrite <- PreH9.
    unfold contribution_151_z.
    destruct (0 <? x) eqn:Hpos.
    2:{ apply Z.ltb_ge in Hpos. lia. }
    rewrite Z.rem_mod_nonneg in PreH1 by lia.
    rewrite Zmod_odd in PreH1.
    destruct (Z.odd x) eqn:Hodd; simpl; lia.
  }
  entailer!.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_2 : double_the_difference_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hprefix : forall (l : list Z) (n : nat),
    (n < length l)%nat ->
    sum_contributions_151 (firstn (S n) l) =
    sum_contributions_151 (firstn n l) + contribution_151_z (nth n l 0)).
  {
    induction l as [|a tl IH]; intros n Hn.
    - simpl in Hn. lia.
    - destruct n as [|n].
      + simpl. lia.
      + simpl.
        replace (sum_contributions_151 match tl with | nil => nil | a0 :: l => a0 :: firstn n l end)
          with (sum_contributions_151 (firstn (S n) tl)) by (destruct tl; reflexivity).
        rewrite IH by (simpl in Hn; lia). lia.
  }
  assert (Hilen : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnext : problem_151_prefix_z input (i + 1) sum).
  {
    unfold problem_151_prefix_z in *.
    rewrite PreH9.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2:{ rewrite Z2Nat.inj_add by lia. simpl. lia. }
    rewrite Hprefix by exact Hilen.
    unfold Znth in PreH8.
    rewrite <- PreH8.
    unfold contribution_151_z.
    destruct (0 <? x) eqn:Hpos.
    - apply Z.ltb_lt in Hpos. lia.
    - simpl. lia.
  }
  entailer!.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_3 : double_the_difference_entail_wit_3_3.
Proof.
  pre_process.
  assert (Hprefix : forall (l : list Z) (n : nat),
    (n < length l)%nat ->
    sum_contributions_151 (firstn (S n) l) =
    sum_contributions_151 (firstn n l) + contribution_151_z (nth n l 0)).
  {
    induction l as [|a tl IH]; intros n Hn.
    - simpl in Hn. lia.
    - destruct n as [|n].
      + simpl. lia.
      + simpl.
        replace (sum_contributions_151 match tl with | nil => nil | a0 :: l => a0 :: firstn n l end)
          with (sum_contributions_151 (firstn (S n) tl)) by (destruct tl; reflexivity).
        rewrite IH by (simpl in Hn; lia). lia.
  }
  assert (Hilen : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hstep_eq : sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) = sum + x * x).
  {
    unfold problem_151_prefix_z in PreH10.
    rewrite PreH10.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2:{ rewrite Z2Nat.inj_add by lia. simpl. lia. }
    rewrite Hprefix by exact Hilen.
    unfold Znth in PreH9.
    rewrite <- PreH9.
    unfold contribution_151_z.
    destruct (0 <? x) eqn:Hpos.
    2:{ apply Z.ltb_ge in Hpos. lia. }
    rewrite Z.rem_mod_nonneg in PreH1 by lia.
    rewrite Zmod_odd in PreH1.
    destruct (Z.odd x) eqn:Hodd; simpl; [lia | exfalso; lia].
  }
  assert (Hnext : problem_151_prefix_z input (i + 1) (sum + x * x)).
  {
    unfold problem_151_prefix_z.
    symmetry. exact Hstep_eq.
  }
  pose proof PreH6 as Hpre_bounds.
  destruct Hpre_bounds as [_ Hbounds].
  pose proof (Hbounds (i + 1) ltac:(split; lia)) as [_ Hupper].
  rewrite Hstep_eq in Hupper.
  assert (Hnonneg : 0 <= sum + x * x) by nia.
  entailer!.
Qed.

Lemma proof_of_double_the_difference_return_wit_1 : double_the_difference_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  assert (Hspec : problem_151_spec_z input sum).
  {
    unfold problem_151_spec_z.
    unfold problem_151_prefix_z in PreH8.
    rewrite PreH8.
    rewrite firstn_all2 by (rewrite Zlength_correct in PreH4; lia).
    reflexivity.
  }
  entailer!.
Qed.
