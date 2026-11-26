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
From SimpleC.EE.CAV.verify_20260716_1801209924_p151_double_the_difference Require Import p151_double_the_difference_goal.
From SimpleC.EE.CAV.verify_20260716_1801209924_p151_double_the_difference Require Import p151_double_the_difference_proof_auto.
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
  remember (Znth i input 0) as x eqn:Hx in *.
  assert (Hupd : sum + x * x = sum_contributions_151 (firstn (Z.to_nat (i + 1)) input)).
  { unfold problem_151_prefix_z in PreH8.
    rewrite PreH8.
    assert (Hodd : Z.odd x = true).
    { pose proof (Z.rem_mod_nonneg x 2 ltac:(lia) ltac:(lia)) as Hrem.
      rewrite Hrem in PreH1.
      pose proof (Zmod_odd x) as Hm.
      rewrite Hm in PreH1.
      destruct (Z.odd x) eqn:H.
      - reflexivity.
      - exfalso. apply PreH1. congruence. }
    assert (Hltb : (0 <? x) = true) by (apply Z.ltb_lt; lia).
    assert (Hlt : (Z.to_nat i < length input)%nat).
    { rewrite <- (Nat2Z.id (length input)).
      apply Z2Nat.inj_lt.
      - lia.
      - apply Nat2Z.is_nonneg.
      - rewrite <- Zlength_correct. rewrite PreH7. lia. }
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    rewrite Nat.add_1_r.
    assert (Hfirstn : forall (l : list Z) (n : nat), (n < length l)%nat -> firstn (S n) l = firstn n l ++ cons (nth n l 0) nil).
    { induction l; intros n Hn; destruct n; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHl. lia. }
    rewrite (Hfirstn input (Z.to_nat i) Hlt).
    assert (Happ : forall l y, sum_contributions_151 (l ++ cons y nil) = sum_contributions_151 l + contribution_151_z y).
    { intros l; induction l as [| a l IHl]; intro y; simpl.
      - lia.
      - rewrite IHl. lia. }
    rewrite Happ.
    replace (nth (Z.to_nat i) input 0) with x by (rewrite Hx; unfold Znth; reflexivity).
    unfold contribution_151_z.
    rewrite Hltb, Hodd.
    simpl.
    lia. }
  destruct PreH6 as [_ Hbound0].
  assert (Hrange : 0 <= i + 1 <= Z.of_nat (length input)).
  { rewrite <- Zlength_correct. rewrite PreH7. lia. }
  specialize (Hbound0 _ Hrange).
  rewrite <- Hupd in Hbound0.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  pre_process.
  remember (Znth i input 0) as x eqn:Hx in *.
  destruct PreH6 as [HForall _].
  assert (Hlt : (Z.to_nat i < length input)%nat).
  { rewrite <- (Nat2Z.id (length input)).
    apply Z2Nat.inj_lt.
    - lia.
    - apply Nat2Z.is_nonneg.
    - rewrite <- Zlength_correct. rewrite PreH7. lia. }
  assert (Hin : In x input).
  { rewrite Hx. unfold Znth. apply nth_In. exact Hlt. }
  rewrite Forall_forall in HForall.
  specialize (HForall _ Hin).
  split_pures.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1 : double_the_difference_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial.
      unfold problem_151_prefix_z in PreH8 |- *.
      remember (Znth i input 0) as x eqn:Hx in *.
      rewrite PreH8.
      assert (Hodd : Z.odd x = true).
      { pose proof (Z.rem_mod_nonneg x 2 ltac:(lia) ltac:(lia)) as Hrem.
        rewrite Hrem in PreH1.
        pose proof (Zmod_odd x) as Hm.
        rewrite Hm in PreH1.
        destruct (Z.odd x) eqn:H.
        - reflexivity.
        - exfalso. apply PreH1. congruence. }
      assert (Hltb : (0 <? x) = true) by (apply Z.ltb_lt; lia).
      assert (Hlt : (Z.to_nat i < length input)%nat).
      { rewrite <- (Nat2Z.id (length input)).
        apply Z2Nat.inj_lt.
        - lia.
        - apply Nat2Z.is_nonneg.
        - rewrite <- Zlength_correct. rewrite PreH7. lia. }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      rewrite Nat.add_1_r.
      assert (Hfirstn : forall (l : list Z) (n : nat), (n < length l)%nat -> firstn (S n) l = firstn n l ++ cons (nth n l 0) nil).
      { induction l; intros n Hn; destruct n; simpl in *; try lia.
        - reflexivity.
        - f_equal. apply IHl. lia. }
      rewrite (Hfirstn input (Z.to_nat i) Hlt).
      assert (Happ : forall l y, sum_contributions_151 (l ++ cons y nil) = sum_contributions_151 l + contribution_151_z y).
      { intros l; induction l as [| a l IHl]; intro y; simpl.
        - lia.
        - rewrite IHl. lia. }
      rewrite Happ.
      replace (nth (Z.to_nat i) input 0) with x by (rewrite Hx; unfold Znth; reflexivity).
      unfold contribution_151_z.
      rewrite Hltb, Hodd.
      simpl.
      lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_2 : double_the_difference_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial.
      unfold problem_151_prefix_z in PreH7 |- *.
      remember (Znth i input 0) as x eqn:Hx in *.
      rewrite PreH7.
      assert (Hltb : (0 <? x) = false) by (apply Z.ltb_ge; lia).
      assert (Hlt : (Z.to_nat i < length input)%nat).
      { rewrite <- (Nat2Z.id (length input)).
        apply Z2Nat.inj_lt.
        - lia.
        - apply Nat2Z.is_nonneg.
        - rewrite <- Zlength_correct. rewrite PreH6. lia. }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      rewrite Nat.add_1_r.
      assert (Hfirstn : forall (l : list Z) (n : nat), (n < length l)%nat -> firstn (S n) l = firstn n l ++ cons (nth n l 0) nil).
      { induction l; intros n Hn; destruct n; simpl in *; try lia.
        - reflexivity.
        - f_equal. apply IHl. lia. }
      rewrite (Hfirstn input (Z.to_nat i) Hlt).
      assert (Happ : forall l y, sum_contributions_151 (l ++ cons y nil) = sum_contributions_151 l + contribution_151_z y).
      { intros l; induction l as [| a l IHl]; intro y; simpl.
        - lia.
        - rewrite IHl. lia. }
      rewrite Happ.
      replace (nth (Z.to_nat i) input 0) with x by (rewrite Hx; unfold Znth; reflexivity).
      unfold contribution_151_z.
      rewrite Hltb.
      simpl.
      lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_3 : double_the_difference_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial.
      unfold problem_151_prefix_z in PreH8 |- *.
      remember (Znth i input 0) as x eqn:Hx in *.
      rewrite PreH8.
      assert (Heven : Z.odd x = false).
      { pose proof (Z.rem_mod_nonneg x 2 ltac:(lia) ltac:(lia)) as Hrem.
        rewrite Hrem in PreH1.
        pose proof (Zmod_odd x) as Hm.
        rewrite Hm in PreH1.
        destruct (Z.odd x) eqn:H.
        - congruence.
        - reflexivity. }
      assert (Hltb : (0 <? x) = true) by (apply Z.ltb_lt; lia).
      assert (Hlt : (Z.to_nat i < length input)%nat).
      { rewrite <- (Nat2Z.id (length input)).
        apply Z2Nat.inj_lt.
        - lia.
        - apply Nat2Z.is_nonneg.
        - rewrite <- Zlength_correct. rewrite PreH7. lia. }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      rewrite Nat.add_1_r.
      assert (Hfirstn : forall (l : list Z) (n : nat), (n < length l)%nat -> firstn (S n) l = firstn n l ++ cons (nth n l 0) nil).
      { induction l; intros n Hn; destruct n; simpl in *; try lia.
        - reflexivity.
        - f_equal. apply IHl. lia. }
      rewrite (Hfirstn input (Z.to_nat i) Hlt).
      assert (Happ : forall l y, sum_contributions_151 (l ++ cons y nil) = sum_contributions_151 l + contribution_151_z y).
      { intros l; induction l as [| a l IHl]; intro y; simpl.
        - lia.
        - rewrite IHl. lia. }
      rewrite Happ.
      replace (nth (Z.to_nat i) input 0) with x by (rewrite Hx; unfold Znth; reflexivity).
      unfold contribution_151_z.
      rewrite Hltb, Heven.
      simpl.
      lia.
Qed.

Lemma proof_of_double_the_difference_return_wit_1 : double_the_difference_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - dump_pre_spatial.
    unfold problem_151_spec_z, problem_151_prefix_z in *.
    rewrite PreH6.
    assert (Hi : i = lst_size_pre) by lia.
    subst i.
    rewrite Zlength_correct in PreH5.
    assert (Hto : Z.to_nat lst_size_pre = length input).
    { rewrite <- PreH5. apply Nat2Z.id. }
    rewrite Hto.
    rewrite firstn_all.
    reflexivity.
Qed.
