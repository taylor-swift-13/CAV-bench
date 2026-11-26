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
From SimpleC.EE.CAV.verify_20260718_0635103571_p151_double_the_difference Require Import p151_double_the_difference_goal.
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
  entailer!.
  unfold problem_151_pre_z in PreH9.
  destruct PreH9 as [Hforall Hrange].
  assert (Hn : (Z.to_nat i < length input)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    rewrite PreH8.
    lia.
  }
  assert (Hstep :
            sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) =
            sum + contribution_151_z (Znth i input 0)).
  { assert (HiNat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
    assert (Hsplit :
              input =
              firstn (Z.to_nat i) input ++
              nth (Z.to_nat i) input 0 :: skipn (S (Z.to_nat i)) input).
    { apply list_split_nth. exact Hn. }
    assert (Happ :
              forall l1 l2 : list Z,
                sum_contributions_151 (l1 ++ l2) =
                sum_contributions_151 l1 + sum_contributions_151 l2).
    { induction l1 as [|a l1 IH]; intros l2; simpl.
      - lia.
      - rewrite IH. lia.
    }
    unfold problem_151_prefix_z in PreH10.
    rewrite HiNat.
    rewrite Hsplit.
    replace (S (Z.to_nat i)) with (length (firstn (Z.to_nat i) input) + 1)%nat
      by (rewrite length_firstn; lia).
    rewrite (firstn_app_2 1).
    simpl.
    assert (HZprefix : i = Zlength (firstn (Z.to_nat i) input)).
    { rewrite Zlength_correct.
      rewrite length_firstn.
      rewrite Nat.min_l by lia.
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite app_Znth2 by lia.
    assert (Hzero : i - Zlength (firstn (Z.to_nat i) input) = 0) by lia.
    rewrite Hzero.
    unfold Znth; simpl.
    rewrite Happ.
    simpl.
    rewrite PreH10.
    lia.
  }
  assert (Hbound :
            0 <= sum + contribution_151_z (Znth i input 0) <= 2147483647).
  { assert (Hi1 : 0 <= i + 1 <= Z.of_nat (length input)).
    { rewrite <- Zlength_correct.
      rewrite PreH8.
      lia.
    }
    specialize (Hrange (i + 1)).
    assert (Hrange' :
              0 <= sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) <= 2147483647).
    { apply Hrange. exact Hi1. }
    rewrite Hstep in Hrange'.
    exact Hrange'.
  }
  unfold contribution_151_z in Hbound.
  assert (Hzpos : (0 <? Znth i input 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Hzpos in Hbound.
  assert (Hxmod : Znth i input 0 mod 2 = 1).
  { destruct (Z.eq_dec (Znth i input 0 mod 2) 0) as [Hz0 | Hz0].
    - exfalso.
      apply PreH1.
      rewrite <- (Z.rem_mod_nonneg (Znth i input 0) 2) in Hz0 by lia.
      exact Hz0.
    - set (r := Znth i input 0 mod 2).
      assert (Hrng : 0 <= r < 2).
      { unfold r.
        apply Z.mod_pos_bound; lia.
      }
      assert (Hrne : r <> 0).
      { subst r.
        exact Hz0.
      }
      assert (Hr1 : r = 1) by lia.
      exact Hr1.
  }
  assert (HOdd : Z.Odd (Znth i input 0)).
  { unfold Z.Odd.
    exists (Znth i input 0 / 2).
    rewrite (Z.div_mod (Znth i input 0) 2) at 1 by lia.
    rewrite Hxmod.
    reflexivity.
  }
  assert (Hodd : Z.odd (Znth i input 0) = true).
  { apply (proj2 (Z.odd_spec (Znth i input 0))).
    exact HOdd.
  }
  assert (Hbound' : 0 <= sum + Znth i input 0 * Znth i input 0 <= 2147483647).
  { rewrite Hodd in Hbound.
    simpl in Hbound.
    exact Hbound.
  }
  split.
  - assert (Hlow : 0 <= sum + Znth i input 0 * Znth i input 0) by exact (proj1 Hbound').
    lia.
  - exact (proj2 Hbound').
Qed.

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  pre_process.
  entailer!.
  unfold problem_151_pre_z in PreH9.
  destruct PreH9 as [Hforall _].
  assert (Hn : (Z.to_nat i < length input)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite Zlength_correct.
    rewrite PreH8.
    lia.
  }
  pose proof (Forall_forall (fun x : Z => (-46340 <= x <= 46340)%Z) input) as Hff.
  apply Hff in Hforall.
  specialize (Hforall (nth (Z.to_nat i) input 0)).
  assert (Hin : In (nth (Z.to_nat i) input 0) input) by (apply nth_In; exact Hn).
  specialize (Hforall Hin).
  unfold Znth in Hforall.
  nia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  right.
  intros lst_size_pre input PreH1 PreH2 PreH3 PreH4.
  pre_process.
  entailer!.
  unfold problem_151_prefix_z.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1 : double_the_difference_entail_wit_2_1.
Proof.
  right.
  intros lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  pre_process.
  entailer!.
  unfold problem_151_prefix_z in PreH8.
  unfold problem_151_pre_z in PreH9.
  destruct PreH9 as [Hforall Hrange].
  assert (Hn : (Z.to_nat i < length input)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite Zlength_correct.
    rewrite PreH6.
    lia.
  }
  assert (Hstep :
            sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) =
            sum + contribution_151_z (Znth i input 0)).
  { assert (HiNat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
    assert (Hsplit :
              input =
              firstn (Z.to_nat i) input ++
              nth (Z.to_nat i) input 0 :: skipn (S (Z.to_nat i)) input).
    { apply list_split_nth. exact Hn. }
    assert (Happ :
              forall l1 l2 : list Z,
                sum_contributions_151 (l1 ++ l2) =
                sum_contributions_151 l1 + sum_contributions_151 l2).
    { induction l1 as [|a l1 IH]; intros l2; simpl.
      - lia.
      - rewrite IH. lia.
    }
    rewrite HiNat.
    rewrite Hsplit.
    replace (S (Z.to_nat i)) with (length (firstn (Z.to_nat i) input) + 1)%nat
      by (rewrite length_firstn; lia).
    rewrite (firstn_app_2 1).
    simpl.
    assert (HZprefix : i = Zlength (firstn (Z.to_nat i) input)).
    { rewrite Zlength_correct.
      rewrite length_firstn.
      rewrite Nat.min_l by lia.
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite app_Znth2 by lia.
    assert (Hzero : i - Zlength (firstn (Z.to_nat i) input) = 0) by lia.
    rewrite Hzero.
    unfold Znth; simpl.
    rewrite Happ.
    simpl.
    rewrite PreH8.
    lia.
  }
  assert (Hxmod : Znth i input 0 mod 2 = 1).
  { destruct (Z.eq_dec (Znth i input 0 mod 2) 0) as [Hz0 | Hz0].
    - exfalso.
      apply PreH1.
      rewrite <- (Z.rem_mod_nonneg (Znth i input 0) 2) in Hz0 by lia.
      exact Hz0.
    - set (r := Znth i input 0 mod 2).
      assert (Hrng : 0 <= r < 2).
      { unfold r.
        apply Z.mod_pos_bound; lia.
      }
      assert (Hrne : r <> 0).
      { subst r.
        exact Hz0.
      }
      assert (Hr1 : r = 1) by lia.
      exact Hr1.
  }
  unfold contribution_151_z.
  assert (Hzpos : (0 <? Znth i input 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Hzpos.
  assert (HOdd : Z.Odd (Znth i input 0)).
  { unfold Z.Odd.
    exists (Znth i input 0 / 2).
    rewrite (Z.div_mod (Znth i input 0) 2) at 1 by lia.
    rewrite Hxmod.
    reflexivity.
  }
  assert (Hodd : Z.odd (Znth i input 0) = true).
  { apply (proj2 (Z.odd_spec (Znth i input 0))).
    exact HOdd.
  }
  rewrite Hodd.
  simpl.
  rewrite Hstep.
  rewrite PreH8.
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_2 : double_the_difference_entail_wit_2_2.
Proof.
  right.
  intros lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  pre_process.
  entailer!.
  unfold problem_151_prefix_z in PreH8.
  unfold problem_151_pre_z in PreH9.
  destruct PreH9 as [Hforall Hrange].
  assert (Hn : (Z.to_nat i < length input)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite Zlength_correct.
    rewrite PreH6.
    lia.
  }
  assert (Hstep :
            sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) =
            sum + contribution_151_z (Znth i input 0)).
  { assert (HiNat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
    assert (Hsplit :
              input =
              firstn (Z.to_nat i) input ++
              nth (Z.to_nat i) input 0 :: skipn (S (Z.to_nat i)) input).
    { apply list_split_nth. exact Hn. }
    assert (Happ :
              forall l1 l2 : list Z,
                sum_contributions_151 (l1 ++ l2) =
                sum_contributions_151 l1 + sum_contributions_151 l2).
    { induction l1 as [|a l1 IH]; intros l2; simpl.
      - lia.
      - rewrite IH. lia.
    }
    rewrite HiNat.
    rewrite Hsplit.
    replace (S (Z.to_nat i)) with (length (firstn (Z.to_nat i) input) + 1)%nat
      by (rewrite length_firstn; lia).
    rewrite (firstn_app_2 1).
    simpl.
    assert (HZprefix : i = Zlength (firstn (Z.to_nat i) input)).
    { rewrite Zlength_correct.
      rewrite length_firstn.
      rewrite Nat.min_l by lia.
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite app_Znth2 by lia.
    assert (Hzero : i - Zlength (firstn (Z.to_nat i) input) = 0) by lia.
    rewrite Hzero.
    unfold Znth; simpl.
    rewrite Happ.
    simpl.
    rewrite PreH8.
    lia.
  }
  unfold contribution_151_z.
  assert (Hzpos : (0 <? Znth i input 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Hzpos.
  destruct (Z.odd (Znth i input 0)) eqn:Hodd.
  - apply (proj1 (Z.odd_spec (Znth i input 0))) in Hodd.
    lia.
  - simpl.
    rewrite Hstep.
    rewrite PreH8.
    reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_3 : double_the_difference_entail_wit_2_3.
Proof.
  right.
  intros lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  pre_process.
  entailer!.
  unfold problem_151_prefix_z in PreH8.
  unfold problem_151_pre_z in PreH9.
  destruct PreH9 as [Hforall Hrange].
  assert (Hn : (Z.to_nat i < length input)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite Zlength_correct.
    rewrite PreH6.
    lia.
  }
  assert (Hstep :
            sum_contributions_151 (firstn (Z.to_nat (i + 1)) input) =
            sum + contribution_151_z (Znth i input 0)).
  { assert (HiNat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
    assert (Hsplit :
              input =
              firstn (Z.to_nat i) input ++
              nth (Z.to_nat i) input 0 :: skipn (S (Z.to_nat i)) input).
    { apply list_split_nth. exact Hn. }
    assert (Happ :
              forall l1 l2 : list Z,
                sum_contributions_151 (l1 ++ l2) =
                sum_contributions_151 l1 + sum_contributions_151 l2).
    { induction l1 as [|a l1 IH]; intros l2; simpl.
      - lia.
      - rewrite IH. lia.
    }
    rewrite HiNat.
    rewrite Hsplit.
    replace (S (Z.to_nat i)) with (length (firstn (Z.to_nat i) input) + 1)%nat
      by (rewrite length_firstn; lia).
    rewrite (firstn_app_2 1).
    simpl.
    assert (HZprefix : i = Zlength (firstn (Z.to_nat i) input)).
    { rewrite Zlength_correct.
      rewrite length_firstn.
      rewrite Nat.min_l by lia.
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite app_Znth2 by lia.
    assert (Hzero : i - Zlength (firstn (Z.to_nat i) input) = 0) by lia.
    rewrite Hzero.
    unfold Znth; simpl.
    rewrite Happ.
    simpl.
    rewrite PreH8.
    lia.
  }
  unfold contribution_151_z.
  assert (Hzpos : (0 <? Znth i input 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Hzpos.
  destruct (Z.odd (Znth i input 0)) eqn:Hodd.
  - apply (proj1 (Z.odd_spec (Znth i input 0))) in Hodd.
    lia.
  - simpl.
    rewrite Hstep.
    rewrite PreH8.
    reflexivity.
Qed.

Lemma proof_of_double_the_difference_return_wit_1 : double_the_difference_return_wit_1.
Proof.
  right.
  intros lst_size_pre input sum i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  pre_process.
  entailer!.
  unfold problem_151_spec_z.
  unfold problem_151_prefix_z in PreH8.
  assert (Hi : i = Zlength input) by lia.
  subst i.
  rewrite firstn_all2 in PreH8 by (rewrite Zlength_correct; lia).
  exact PreH8.
Qed.
