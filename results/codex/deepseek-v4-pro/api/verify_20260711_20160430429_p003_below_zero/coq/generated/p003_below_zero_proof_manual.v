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
From SimpleC.EE.CAV.verify_20260711_20160430429_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  - dump_pre_spatial.
    assert (Hsum : sum (sublist 0 i l) + Znth i l 0 = sum (sublist 0 (i + 1) l)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i l) by lia.
      simpl. lia.
    }
    assert (Hi_range : 0 <= i < operations_size_pre) by lia.
    specialize (H2 i Hi_range).
    destruct H2 as [Hlo Hhi].
    rewrite H3. lia.
  - dump_pre_spatial.
    assert (Hsum : sum (sublist 0 i l) + Znth i l 0 = sum (sublist 0 (i + 1) l)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i l) by lia.
      simpl. lia.
    }
    assert (Hi_range : 0 <= i < operations_size_pre) by lia.
    specialize (H2 i Hi_range).
    destruct H2 as [Hlo Hhi].
    rewrite H3. lia.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum_eq : sum (sublist 0 i l) + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl. lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      rewrite H4.
      exact Hsum_eq.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk_range : 0 <= k < i \/ k = i) by lia.
      destruct Hk_range as [Hk_lt | Hk_eq].
      * apply H5. lia.
      * subst k.
        rewrite <- Hsum_eq.
        rewrite <- H4.
        lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  pre_process.
  left.
  split; [reflexivity |].
  split.
  - assert (Hi : i = operations_size_pre) by lia.
    subst i.
    exact H4.
  - exact H5.
Qed.

Lemma proof_of_p003_below_zero_return_wit_2 : p003_below_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum_eq : sum (sublist 0 i l) + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl. lia.
  }
  right.
  exists i.
  repeat split.
  - intros Hneq; discriminate Hneq.
  - exact H1.
  - exact H0.
  - rewrite <- Hsum_eq.
    rewrite <- H4.
    exact H.
  - exact H6.
Qed.
