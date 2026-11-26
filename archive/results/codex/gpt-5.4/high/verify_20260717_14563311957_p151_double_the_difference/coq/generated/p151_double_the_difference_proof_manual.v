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
From SimpleC.EE.CAV.verify_20260717_14563311957_p151_double_the_difference Require Import p151_double_the_difference_goal.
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
  assert (Hnext : problem_151_prefix_z input (i + 1) (sum + x * x)).
  {
    unfold problem_151_prefix_z in *.
    rewrite PreH7.
    replace (firstn (Z.to_nat i) input) with (sublist 0 i input) by reflexivity.
    change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
    rewrite (sublist_split 0 (i + 1) i input) by lia.
    rewrite (sublist_single 0 i input) by lia.
    rewrite <- PreH8.
    assert (Hcontrib : contribution_151_z x = x * x).
    {
      unfold contribution_151_z.
      assert (Hpos : (0 <? x) = true) by (apply Z.ltb_lt; lia).
      rewrite Hpos.
      assert (Hodd : Z.odd x = true).
      {
        destruct (Z.odd x) eqn:Hodd.
        - reflexivity.
        - pose proof (Zrem_odd x) as Hmod.
          rewrite Hodd in Hmod.
          exfalso.
          apply PreH1.
          exact Hmod.
      }
      rewrite Hodd.
      reflexivity.
    }
    clear PreH7.
    induction (sublist 0 i input) as [| a prefix IH]; simpl;
      [rewrite Hcontrib; lia | rewrite <- Z.add_assoc; rewrite IH; lia].
  }
  unfold problem_151_pre_z in PreH6.
  destruct PreH6 as [_ Hbounds].
  pose proof (Hbounds (i + 1)) as Hnext_bounds.
  assert (0 <= i + 1 <= Z.of_nat (length input)).
  {
    rewrite <- Zlength_correct.
    lia.
  }
  specialize (Hnext_bounds H).
  unfold problem_151_prefix_z in Hnext.
  rewrite <- Hnext in Hnext_bounds.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  pre_process.
  assert (Hnext : problem_151_prefix_z input (i + 1) (sum + x * x)).
  {
    unfold problem_151_prefix_z in *.
    rewrite PreH7.
    replace (firstn (Z.to_nat i) input) with (sublist 0 i input) by reflexivity.
    change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
    rewrite (sublist_split 0 (i + 1) i input) by lia.
    rewrite (sublist_single 0 i input) by lia.
    rewrite <- PreH8.
    assert (Hcontrib : contribution_151_z x = x * x).
    {
      unfold contribution_151_z.
      assert (Hpos : (0 <? x) = true) by (apply Z.ltb_lt; lia).
      rewrite Hpos.
      assert (Hodd : Z.odd x = true).
      {
        destruct (Z.odd x) eqn:Hodd.
        - reflexivity.
        - pose proof (Zrem_odd x) as Hmod.
          rewrite Hodd in Hmod.
          exfalso.
          apply PreH1.
          exact Hmod.
      }
      rewrite Hodd.
      reflexivity.
    }
    clear PreH7.
    induction (sublist 0 i input) as [| a prefix IH]; simpl;
      [rewrite Hcontrib; lia | rewrite <- Z.add_assoc; rewrite IH; lia].
  }
  unfold problem_151_pre_z in PreH6.
  destruct PreH6 as [_ Hbounds].
  pose proof (Hbounds i) as Hcur_bounds.
  pose proof (Hbounds (i + 1)) as Hnext_bounds.
  assert (0 <= i <= Z.of_nat (length input)).
  {
    rewrite <- Zlength_correct.
    lia.
  }
  specialize (Hcur_bounds H).
  assert (0 <= i + 1 <= Z.of_nat (length input)).
  {
    rewrite <- Zlength_correct.
    lia.
  }
  specialize (Hnext_bounds H0).
  unfold problem_151_prefix_z in PreH7, Hnext.
  rewrite <- PreH7 in Hcur_bounds.
  rewrite <- Hnext in Hnext_bounds.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2 : double_the_difference_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_1 : double_the_difference_entail_wit_3_1.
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
      unfold problem_151_prefix_z in *.
      rewrite PreH7.
      replace (firstn (Z.to_nat i) input) with (sublist 0 i input) by reflexivity.
      change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
      rewrite (sublist_split 0 (i + 1) i input) by lia.
      rewrite (sublist_single 0 i input) by lia.
      rewrite <- PreH8.
      assert (Hcontrib : contribution_151_z x = x * x).
      {
        unfold contribution_151_z.
        assert (Hpos : (0 <? x) = true) by (apply Z.ltb_lt; lia).
        rewrite Hpos.
        assert (Hodd : Z.odd x = true).
        {
          destruct (Z.odd x) eqn:Hodd.
          - reflexivity.
          - pose proof (Zrem_odd x) as Hmod.
            rewrite Hodd in Hmod.
            exfalso.
            apply PreH1.
            exact Hmod.
        }
        rewrite Hodd.
        reflexivity.
      }
      clear PreH7.
      induction (sublist 0 i input) as [| a prefix IH]; simpl;
        [rewrite Hcontrib; lia | rewrite <- Z.add_assoc; rewrite IH; lia].
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_2 : double_the_difference_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial.
      unfold problem_151_prefix_z in *.
      rewrite PreH6.
      replace (firstn (Z.to_nat i) input) with (sublist 0 i input) by reflexivity.
      change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
      rewrite (sublist_split 0 (i + 1) i input) by lia.
      rewrite (sublist_single 0 i input) by lia.
      rewrite <- PreH7.
      assert (Hcontrib : contribution_151_z x = 0).
      {
        unfold contribution_151_z.
        assert (Hpos : (0 <? x) = false) by (apply Z.ltb_ge; lia).
        rewrite Hpos.
        reflexivity.
      }
      clear PreH6.
      induction (sublist 0 i input) as [| a prefix IH]; simpl;
        [rewrite Hcontrib; lia | rewrite IH; lia].
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_3 : double_the_difference_entail_wit_3_3.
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
      unfold problem_151_prefix_z in *.
      rewrite PreH7.
      replace (firstn (Z.to_nat i) input) with (sublist 0 i input) by reflexivity.
      change (firstn (Z.to_nat (i + 1)) input) with (sublist 0 (i + 1) input).
      rewrite (sublist_split 0 (i + 1) i input) by lia.
      rewrite (sublist_single 0 i input) by lia.
      rewrite <- PreH8.
      assert (Hcontrib : contribution_151_z x = 0).
      {
        unfold contribution_151_z.
        assert (Hpos : (0 <? x) = true) by (apply Z.ltb_lt; lia).
        rewrite Hpos.
        assert (Hodd_false : Z.odd x = false).
        {
          destruct (Z.odd x) eqn:Hodd.
          - pose proof (Zrem_odd x) as Hmod.
            rewrite Hodd in Hmod.
            rewrite Z.sgn_pos in Hmod by lia.
            rewrite PreH1 in Hmod.
            discriminate.
          - reflexivity.
        }
        rewrite Hodd_false.
        reflexivity.
      }
      clear PreH7.
      induction (sublist 0 i input) as [| a prefix IH]; simpl;
        [rewrite Hcontrib; lia | rewrite IH; lia].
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
    rewrite PreH6.
    rewrite Zlength_correct in PreH4.
    rewrite firstn_all2 by lia.
    reflexivity.
Qed.
