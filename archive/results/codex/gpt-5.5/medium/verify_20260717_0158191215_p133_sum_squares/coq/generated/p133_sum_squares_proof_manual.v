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
From SimpleC.EE.CAV.verify_20260717_0158191215_p133_sum_squares Require Import p133_sum_squares_goal.
From SimpleC.EE.CAV.verify_20260717_0158191215_p133_sum_squares Require Import p133_sum_squares_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p133_sum_squares.
Local Open Scope sac.

Lemma proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (Hd & _).
    right; lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (Hd & _).
    lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (Hd & _).
    right; lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (Hd & _).
    lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (_ & _ & Hz & _ & _).
    assert (Hceil : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = q + 1).
    {
      unfold ceil_ratio_133.
      rewrite <- PreH9, <- PreH10.
      assert (Hrpos : (0 <? r) = true) by (apply Z.ltb_lt; lia).
      rewrite Hrpos.
      reflexivity.
    }
    rewrite Hceil in Hz.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (_ & _ & Hz & _ & _).
    assert (Hceil : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = q + 1).
    {
      unfold ceil_ratio_133.
      rewrite <- PreH9, <- PreH10.
      assert (Hrpos : (0 <? r) = true) by (apply Z.ltb_lt; lia).
      rewrite Hrpos.
      reflexivity.
    }
    rewrite Hceil in Hz.
    lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH5.
    destruct PreH5 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (_ & _ & _ & _ & Hsum_bound).
    unfold problem_133_prefix_z in PreH11.
    subst sum z.
    assert (Hstep :
      sum_squares_ratio_133
        (firstn (Z.to_nat (i + 1)) nums)
        (firstn (Z.to_nat (i + 1)) dens) =
      sum_squares_ratio_133
        (firstn (Z.to_nat i) nums)
        (firstn (Z.to_nat i) dens) +
      ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) *
      ceil_ratio_133 (Znth i nums 0) (Znth i dens 0)).
    {
      assert (Happ : forall ns ds n d,
        length ns = length ds ->
        sum_squares_ratio_133 (ns ++ n :: nil) (ds ++ d :: nil) =
        sum_squares_ratio_133 ns ds + ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        induction ns as [|n0 ns IH]; intros ds n d Hlen; destruct ds as [|d0 ds]; simpl in *; try lia.
        rewrite IH by lia.
        lia.
      }
      replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i nums) by lia.
      rewrite (sublist_split 0 (i + 1) i dens) by lia.
      rewrite (sublist_single 0 i nums) by lia.
      rewrite (sublist_single 0 i dens) by lia.
      rewrite Happ by (rewrite !sublist_length; lia).
      reflexivity.
    }
    rewrite Hstep in Hsum_bound.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH5.
    destruct PreH5 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (_ & _ & _ & _ & Hsum_bound).
    unfold problem_133_prefix_z in PreH11.
    subst sum z.
    assert (Hstep :
      sum_squares_ratio_133
        (firstn (Z.to_nat (i + 1)) nums)
        (firstn (Z.to_nat (i + 1)) dens) =
      sum_squares_ratio_133
        (firstn (Z.to_nat i) nums)
        (firstn (Z.to_nat i) dens) +
      ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) *
      ceil_ratio_133 (Znth i nums 0) (Znth i dens 0)).
    {
      assert (Happ : forall ns ds n d,
        length ns = length ds ->
        sum_squares_ratio_133 (ns ++ n :: nil) (ds ++ d :: nil) =
        sum_squares_ratio_133 ns ds + ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        induction ns as [|n0 ns IH]; intros ds n d Hlen; destruct ds as [|d0 ds]; simpl in *; try lia.
        rewrite IH by lia.
        lia.
      }
      replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i nums) by lia.
      rewrite (sublist_split 0 (i + 1) i dens) by lia.
      rewrite (sublist_single 0 i nums) by lia.
      rewrite (sublist_single 0 i dens) by lia.
      rewrite Happ by (rewrite !sublist_length; lia).
      reflexivity.
    }
    rewrite Hstep in Hsum_bound.
    lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH5.
    destruct PreH5 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (_ & _ & _ & Hz & _).
    subst z.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH5.
    destruct PreH5 as [_ Hpre_all].
    pose proof (Hpre_all i ltac:(lia)) as Hpre.
    destruct Hpre as (_ & _ & _ & Hz & _).
    subst z.
    lia.
Qed. 

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_sum_squares_entail_wit_3_1 : sum_squares_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures; dump_pre_spatial; try lia; auto.
    subst z q.
    unfold ceil_ratio_133.
    rewrite <- PreH10.
    assert (Hrnonpos : (0 <? r) = false) by (apply Z.ltb_ge; lia).
    rewrite Hrnonpos.
    reflexivity.
Qed. 

Lemma proof_of_sum_squares_entail_wit_3_2 : sum_squares_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures; dump_pre_spatial; try lia; auto.
    subst q.
    unfold ceil_ratio_133.
    rewrite <- PreH10.
    assert (Hrpos : (0 <? r) = true) by (apply Z.ltb_lt; lia).
    rewrite Hrpos.
    reflexivity.
Qed. 

Lemma proof_of_sum_squares_entail_wit_4 : sum_squares_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures; dump_pre_spatial; try lia; auto.
    subst z.
    unfold problem_133_prefix_z in *.
    assert (Hstep :
      sum_squares_ratio_133
        (firstn (Z.to_nat (i + 1)) nums)
        (firstn (Z.to_nat (i + 1)) dens) =
      sum_squares_ratio_133
        (firstn (Z.to_nat i) nums)
        (firstn (Z.to_nat i) dens) +
      ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) *
      ceil_ratio_133 (Znth i nums 0) (Znth i dens 0)).
    {
      assert (Happ : forall ns ds n d,
        length ns = length ds ->
        sum_squares_ratio_133 (ns ++ n :: nil) (ds ++ d :: nil) =
        sum_squares_ratio_133 ns ds + ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        induction ns as [|n0 ns IH]; intros ds n d Hlen; destruct ds as [|d0 ds]; simpl in *; try lia.
        rewrite IH by lia.
        lia.
      }
      replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i nums) by lia.
      rewrite (sublist_split 0 (i + 1) i dens) by lia.
      rewrite (sublist_single 0 i nums) by lia.
      rewrite (sublist_single 0 i dens) by lia.
      rewrite Happ by (rewrite !sublist_length; lia).
      reflexivity.
    }
    rewrite Hstep.
    lia.
Qed. 

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - dump_pre_spatial.
    assert (Hi : i = size_pre) by lia.
    subst i.
    unfold problem_133_spec_z, problem_133_prefix_z in *.
    rewrite firstn_all2 in PreH9 by (rewrite Zlength_correct in PreH4; lia).
    rewrite firstn_all2 in PreH9 by (rewrite Zlength_correct in PreH5; lia).
    exact PreH9.
Qed. 
