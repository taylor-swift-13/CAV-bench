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
From SimpleC.EE.CAV.verify_20260717_02102027251_p151_double_the_difference Require Import p151_double_the_difference_goal.
From SimpleC.EE.CAV.verify_20260717_02102027251_p151_double_the_difference Require Import p151_double_the_difference_proof_auto.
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
  unfold problem_151_pre_z in PreH6.
  unfold problem_151_prefix_z in PreH10.
  destruct PreH6 as [HForall Hprefix_bound].
  assert (Hstep_firstn: forall (A : Type) (l : list A) n (d : A),
    (n < length l)%nat ->
    firstn (S n) l = firstn n l ++ (nth n l d :: nil)).
  {
    induction l as [|a l IH]; intros [|n] d Hn; simpl in *; try lia; auto.
    rewrite (IH n d) by lia. reflexivity.
  }
  assert (Hsum_app: forall l y,
    sum_contributions_151 (l ++ (y :: nil)) =
    sum_contributions_151 l + contribution_151_z y).
  {
    induction l as [|a l IH]; intros y; simpl; try lia.
    rewrite IH. lia.
  }
  assert (Hx_bound : -46340 <= x <= 46340).
  {
    subst x. apply Forall_forall with (x := Znth i input 0) in HForall.
    - exact HForall.
    - unfold Znth. apply nth_In.
      apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia.
  }
  assert (Hodd : Z.odd x = true).
  {
    rewrite Zodd_mod. apply (proj1 (Zeq_is_eq_bool _ _)).
    assert (Htwo : 0 < 2) by lia.
    destruct (Z.mod_pos_bound x 2 Htwo) as [Hmodlo Hmodhi].
    assert (Hmod_cases : x mod 2 = 0 \/ x mod 2 = 1) by lia.
    destruct Hmod_cases as [Hmod0 | Hmod1].
    - exfalso. apply PreH1. rewrite Z.rem_mod_nonneg by lia. exact Hmod0.
    - exact Hmod1.
  }
  assert (Hposb : (0 <? x) = true) by (apply Z.ltb_lt; lia).
  assert (Hprefix_next :
    problem_151_prefix_z input (i + 1) (sum + x * x)).
  {
    unfold problem_151_prefix_z.
    rewrite PreH10.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite Hstep_firstn with (d := 0)
      by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia;
          rewrite <- Zlength_correct; lia).
    rewrite Hsum_app.
    replace (nth (Z.to_nat i) input 0) with x
      by (subst x; unfold Znth; reflexivity).
    unfold contribution_151_z.
    rewrite Hposb, Hodd. simpl. lia.
  }
  unfold problem_151_prefix_z in Hprefix_next.
  specialize (Hprefix_bound (i + 1)).
  assert (0 <= i + 1 <= Z.of_nat (length input)) by (rewrite <- Zlength_correct; lia).
  specialize (Hprefix_bound H).
  rewrite <- Hprefix_next in Hprefix_bound.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  pre_process.
  unfold problem_151_pre_z in PreH6.
  destruct PreH6 as [HForall Hprefix_bound].
  assert (Hx_bound : -46340 <= x <= 46340).
  {
    subst x. apply Forall_forall with (x := Znth i input 0) in HForall.
    - exact HForall.
    - unfold Znth. apply nth_In.
      apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_double_the_difference_entail_wit_3_1 : double_the_difference_entail_wit_3_1.
Proof.
  pre_process.
  unfold problem_151_prefix_z in *.
  assert (Hstep_firstn: forall (A : Type) (l : list A) n (d : A),
    (n < length l)%nat ->
    firstn (S n) l = firstn n l ++ (nth n l d :: nil)).
  {
    induction l as [|a l IH]; intros [|n] d Hn; simpl in *; try lia; auto.
    rewrite (IH n d) by lia. reflexivity.
  }
  assert (Hsum_app: forall l y,
    sum_contributions_151 (l ++ (y :: nil)) =
    sum_contributions_151 l + contribution_151_z y).
  {
    induction l as [|a l IH]; intros y; simpl; try lia.
    rewrite IH. lia.
  }
  assert (Hodd : Z.odd x = true).
  {
    rewrite Zodd_mod. apply (proj1 (Zeq_is_eq_bool _ _)).
    assert (Htwo : 0 < 2) by lia.
    destruct (Z.mod_pos_bound x 2 Htwo) as [Hmodlo Hmodhi].
    assert (Hmod_cases : x mod 2 = 0 \/ x mod 2 = 1) by lia.
    destruct Hmod_cases as [Hmod0 | Hmod1].
    - exfalso. apply PreH1. rewrite Z.rem_mod_nonneg by lia. exact Hmod0.
    - exact Hmod1.
  }
  assert (Hposb : (0 <? x) = true) by (apply Z.ltb_lt; lia).
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite PreH10.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite Hstep_firstn with (d := 0)
        by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia;
            rewrite <- Zlength_correct; lia).
      rewrite Hsum_app.
      replace (nth (Z.to_nat i) input 0) with x
        by (subst x; unfold Znth; reflexivity).
      unfold contribution_151_z.
      rewrite Hposb, Hodd. simpl. lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_2 : double_the_difference_entail_wit_3_2.
Proof.
  pre_process.
  unfold problem_151_prefix_z in *.
  assert (Hstep_firstn: forall (A : Type) (l : list A) n (d : A),
    (n < length l)%nat ->
    firstn (S n) l = firstn n l ++ (nth n l d :: nil)).
  {
    induction l as [|a l IH]; intros [|n] d Hn; simpl in *; try lia; auto.
    rewrite (IH n d) by lia. reflexivity.
  }
  assert (Hsum_app: forall l y,
    sum_contributions_151 (l ++ (y :: nil)) =
    sum_contributions_151 l + contribution_151_z y).
  {
    induction l as [|a l IH]; intros y; simpl; try lia.
    rewrite IH. lia.
  }
  assert (Hposb : (0 <? x) = false) by (apply Z.ltb_ge; lia).
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite PreH9.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite Hstep_firstn with (d := 0)
        by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia;
            rewrite <- Zlength_correct; lia).
      rewrite Hsum_app.
      replace (nth (Z.to_nat i) input 0) with x
        by (subst x; unfold Znth; reflexivity).
      unfold contribution_151_z.
      rewrite Hposb. simpl. lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_3 : double_the_difference_entail_wit_3_3.
Proof.
  pre_process.
  unfold problem_151_prefix_z in *.
  assert (Hstep_firstn: forall (A : Type) (l : list A) n (d : A),
    (n < length l)%nat ->
    firstn (S n) l = firstn n l ++ (nth n l d :: nil)).
  {
    induction l as [|a l IH]; intros [|n] d Hn; simpl in *; try lia; auto.
    rewrite (IH n d) by lia. reflexivity.
  }
  assert (Hsum_app: forall l y,
    sum_contributions_151 (l ++ (y :: nil)) =
    sum_contributions_151 l + contribution_151_z y).
  {
    induction l as [|a l IH]; intros y; simpl; try lia.
    rewrite IH. lia.
  }
  assert (Hodd : Z.odd x = false).
  {
    rewrite Zodd_mod.
    destruct (Zeq_bool (x mod 2) 1) eqn:Hmod; auto.
    apply Zeq_bool_eq in Hmod.
    assert (Hxmod0 : x mod 2 = 0).
    { rewrite <- Z.rem_mod_nonneg by lia. exact PreH1. }
    lia.
  }
  assert (Hposb : (0 <? x) = true) by (apply Z.ltb_lt; lia).
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite PreH10.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite Hstep_firstn with (d := 0)
        by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia;
            rewrite <- Zlength_correct; lia).
      rewrite Hsum_app.
      replace (nth (Z.to_nat i) input 0) with x
        by (subst x; unfold Znth; reflexivity).
      unfold contribution_151_z.
      rewrite Hposb, Hodd. simpl. lia.
Qed.

Lemma proof_of_double_the_difference_return_wit_1 : double_the_difference_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - dump_pre_spatial.
    unfold problem_151_prefix_z in PreH8.
    unfold problem_151_spec_z.
    assert (Hi : i = lst_size_pre) by lia.
    subst i.
    rewrite PreH8.
    replace (Z.to_nat lst_size_pre) with (length input).
    2: { rewrite <- PreH4. rewrite Zlength_correct. symmetry. apply Nat2Z.id. }
    rewrite firstn_all.
    reflexivity.
Qed. 
