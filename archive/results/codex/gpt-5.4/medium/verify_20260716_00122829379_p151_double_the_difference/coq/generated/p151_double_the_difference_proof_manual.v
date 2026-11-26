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
From SimpleC.EE.CAV.verify_20260716_00122829379_p151_double_the_difference Require Import p151_double_the_difference_goal.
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
  left.
  pre_process.
  assert (Happend :
    forall prefix x,
      sum_contributions_151 (prefix ++ x :: nil) =
      sum_contributions_151 prefix + contribution_151_z x).
  {
    intros prefix x.
    induction prefix as [|a prefix IH]; simpl; lia.
  }
  destruct PreH7 as [_ Hprefix_bounds].
  assert (Hstep :
    sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) =
    sum + (Znth i input 0 * Znth i input 0)).
  {
    unfold problem_151_prefix_z in PreH10.
    change (firstn (Z.to_nat i) input) with (sublist 0 i input) in PreH10.
    change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
    rewrite (sublist_split 0 (i + 1) i input) by lia.
    rewrite (sublist_single 0 i input) by lia.
    rewrite Happend.
    rewrite PreH10.
    unfold contribution_151_z.
    assert (Hpos : (0 <? Znth i input 0) = true) by (apply Z.ltb_lt; lia).
    assert (Hodd : Z.odd (Znth i input 0) = true).
    {
      destruct (Z.even (Znth i input 0)) eqn:Heven.
      - assert (Hxmod : (Znth i input 0 mod 2)%Z <> 0%Z).
        {
          assert (Hrem : (Znth i input 0 % 2)%Z = (Znth i input 0 mod 2)%Z)
            by (apply Z.rem_mod_nonneg; lia).
          rewrite <- Hrem.
          exact PreH1.
        }
        rewrite Zmod_even in Hxmod.
        rewrite Heven in Hxmod.
        simpl in Hxmod.
        contradiction.
      - rewrite Zodd_even_bool.
        rewrite Heven.
        reflexivity.
    }
    rewrite Hpos, Hodd.
    simpl.
    lia.
  }
  specialize (Hprefix_bounds (i + 1)).
  assert (Hrange : 0 <= i + 1 <= Z.of_nat (length input)).
  {
    rewrite <- Zlength_correct.
    lia.
  }
  specialize (Hprefix_bounds Hrange).
  split_pures.
  - dump_pre_spatial.
    rewrite <- Hstep.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  left.
  pre_process.
  assert (Happend :
    forall prefix x,
      sum_contributions_151 (prefix ++ x :: nil) =
      sum_contributions_151 prefix + contribution_151_z x).
  {
    intros prefix x.
    induction prefix as [|a prefix IH]; simpl; lia.
  }
  destruct PreH7 as [_ Hprefix_bounds].
  assert (Hsum_nonneg : 0 <= sum).
  {
    specialize (Hprefix_bounds i).
    assert (Hrange : 0 <= i <= Z.of_nat (length input)).
    {
      rewrite <- Zlength_correct.
      lia.
    }
    specialize (Hprefix_bounds Hrange).
    unfold problem_151_prefix_z in PreH10.
    lia.
  }
  assert (Hstep :
    sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) =
    sum + (Znth i input 0 * Znth i input 0)).
  {
    unfold problem_151_prefix_z in PreH10.
    change (firstn (Z.to_nat i) input) with (sublist 0 i input) in PreH10.
    change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
    rewrite (sublist_split 0 (i + 1) i input) by lia.
    rewrite (sublist_single 0 i input) by lia.
    rewrite Happend.
    rewrite PreH10.
    unfold contribution_151_z.
    assert (Hpos : (0 <? Znth i input 0) = true) by (apply Z.ltb_lt; lia).
    assert (Hodd : Z.odd (Znth i input 0) = true).
    {
      destruct (Z.even (Znth i input 0)) eqn:Heven.
      - assert (Hxmod : (Znth i input 0 mod 2)%Z <> 0%Z).
        {
          assert (Hrem : (Znth i input 0 % 2)%Z = (Znth i input 0 mod 2)%Z)
            by (apply Z.rem_mod_nonneg; lia).
          rewrite <- Hrem.
          exact PreH1.
        }
        rewrite Zmod_even in Hxmod.
        rewrite Heven in Hxmod.
        simpl in Hxmod.
        contradiction.
      - rewrite Zodd_even_bool.
        rewrite Heven.
        reflexivity.
    }
    rewrite Hpos, Hodd.
    simpl.
    lia.
  }
  specialize (Hprefix_bounds (i + 1)).
  assert (Hrange : 0 <= i + 1 <= Z.of_nat (length input)).
  {
    rewrite <- Zlength_correct.
    lia.
  }
  specialize (Hprefix_bounds Hrange).
  split_pures.
  - dump_pre_spatial.
    destruct Hprefix_bounds as [_ Hprefix_upper].
    rewrite Hstep in Hprefix_upper.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1_split_goal_1 :
  double_the_difference_entail_wit_1_split_goal_1.
Proof.
  unfold double_the_difference_entail_wit_1_split_goal_1.
  intros.
  unfold problem_151_prefix_z.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1_split_goal_1 :
  double_the_difference_entail_wit_2_1_split_goal_1.
Proof.
  unfold double_the_difference_entail_wit_2_1_split_goal_1.
  intros.
  unfold problem_151_prefix_z in *.
  assert (Happend :
    forall prefix x,
      sum_contributions_151 (prefix ++ x :: nil) =
      sum_contributions_151 prefix + contribution_151_z x).
  {
    intros prefix x.
    induction prefix as [|a prefix IH]; simpl; lia.
  }
  change (firstn (Z.to_nat i) input) with (sublist 0 i input) in PreH10.
  change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
  rewrite (sublist_split 0 (i + 1) i input) by lia.
  rewrite (sublist_single 0 i input) by lia.
  rewrite Happend.
  rewrite PreH10.
  unfold contribution_151_z.
  assert (Hpos : (0 <? Znth i input 0) = true) by (apply Z.ltb_lt; lia).
  assert (Hodd : Z.odd (Znth i input 0) = true).
  {
    destruct (Z.even (Znth i input 0)) eqn:Heven.
    - assert (Hxmod : (Znth i input 0 mod 2)%Z <> 0%Z).
      {
        assert (Hrem : (Znth i input 0 % 2)%Z = (Znth i input 0 mod 2)%Z)
          by (apply Z.rem_mod_nonneg; lia).
        rewrite <- Hrem.
        exact PreH1.
      }
      rewrite Zmod_even in Hxmod.
      rewrite Heven in Hxmod.
      simpl in Hxmod.
      contradiction.
    - rewrite Zodd_even_bool.
      rewrite Heven.
      reflexivity.
  }
  rewrite Hpos, Hodd.
  simpl.
  lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1 : double_the_difference_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      exact (proof_of_double_the_difference_entail_wit_2_1_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_2_split_goal_1 :
  double_the_difference_entail_wit_2_2_split_goal_1.
Proof.
  unfold double_the_difference_entail_wit_2_2_split_goal_1.
  intros.
  unfold problem_151_prefix_z in *.
  assert (Happend :
    forall prefix x,
      sum_contributions_151 (prefix ++ x :: nil) =
      sum_contributions_151 prefix + contribution_151_z x).
  {
    intros prefix x.
    induction prefix as [|a prefix IH]; simpl; lia.
  }
  change (firstn (Z.to_nat i) input) with (sublist 0 i input) in PreH9.
  change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
  rewrite (sublist_split 0 (i + 1) i input) by lia.
  rewrite (sublist_single 0 i input) by lia.
  rewrite Happend.
  rewrite PreH9.
  unfold contribution_151_z.
  assert (Hnpos : (0 <? Znth i input 0) = false) by (apply Z.ltb_ge; lia).
  rewrite Hnpos.
  simpl.
  lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_2 : double_the_difference_entail_wit_2_2.
Proof.
  pre_process.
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
      exact (proof_of_double_the_difference_entail_wit_2_2_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_3_split_goal_1 :
  double_the_difference_entail_wit_2_3_split_goal_1.
Proof.
  unfold double_the_difference_entail_wit_2_3_split_goal_1.
  intros.
  unfold problem_151_prefix_z in *.
  assert (Happend :
    forall prefix x,
      sum_contributions_151 (prefix ++ x :: nil) =
      sum_contributions_151 prefix + contribution_151_z x).
  {
    intros prefix x.
    induction prefix as [|a prefix IH]; simpl; lia.
  }
  change (firstn (Z.to_nat i) input) with (sublist 0 i input) in PreH10.
  change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
  rewrite (sublist_split 0 (i + 1) i input) by lia.
  rewrite (sublist_single 0 i input) by lia.
  rewrite Happend.
  rewrite PreH10.
  unfold contribution_151_z.
  assert (Hpos : (0 <? Znth i input 0) = true) by (apply Z.ltb_lt; lia).
  assert (Hodd_false : Z.odd (Znth i input 0) = false).
  {
    destruct (Z.even (Znth i input 0)) eqn:Heven.
    - rewrite Zodd_even_bool.
      rewrite Heven.
      reflexivity.
    - assert (Hxmod : (Znth i input 0 mod 2)%Z = 0%Z).
      {
        assert (Hrem : (Znth i input 0 % 2)%Z = (Znth i input 0 mod 2)%Z)
          by (apply Z.rem_mod_nonneg; lia).
        rewrite <- Hrem.
        exact PreH1.
      }
      rewrite Zmod_even in Hxmod.
      rewrite Heven in Hxmod.
      simpl in Hxmod.
      discriminate Hxmod.
  }
  rewrite Hpos, Hodd_false.
  simpl.
  lia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_3 : double_the_difference_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      exact (proof_of_double_the_difference_entail_wit_2_3_split_goal_1
        lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_double_the_difference_return_wit_1 : double_the_difference_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - dump_pre_spatial.
    assert (Hi : i = lst_size_pre) by lia.
    subst i.
    unfold problem_151_spec_z, problem_151_prefix_z in *.
    rewrite PreH8.
    f_equal.
    assert (Hlen : Z.to_nat lst_size_pre = length input).
    {
      pose proof (Zlength_correct input) as Hzlen.
      rewrite Hzlen in PreH4.
      rewrite <- PreH4.
      rewrite Nat2Z.id.
      reflexivity.
    }
    rewrite Hlen.
    apply firstn_all.
Qed.
