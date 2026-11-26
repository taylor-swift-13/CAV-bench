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
From SimpleC.EE.CAV.verify_20260718_12243312598_p035_max_element Require Import p035_max_element_goal.
From SimpleC.EE.CAV.verify_20260718_12243312598_p035_max_element Require Import p035_max_element_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p035_max_element.
Local Open Scope sac.

Lemma proof_of_max_element_entail_wit_1_split_goal_1 : max_element_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_element_entail_wit_1 : max_element_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_35_prefix, problem_35_pre in *.
      unfold Znth.
      replace (Z.to_nat 1) with 1%nat by lia.
      destruct xs as [|x0 rest].
      * congruence.
      * simpl. split.
        -- left. reflexivity.
        -- intros x Hin. simpl in Hin. destruct Hin as [H | []]. subst x. lia.
Qed.

Lemma proof_of_max_element_entail_wit_2_1_split_goal_1 : max_element_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_element_entail_wit_2_1 : max_element_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_35_prefix in *.
      assert (H0i : 0 <= i) by lia.
      assert (Hirange : 0 <= i < Zlength xs) by (rewrite Hlen; lia).
      assert (Hilt : (Z.to_nat i < length xs)%nat)
        by (rewrite Zlength_correct in Hirange; lia).
      assert (Hdecomp :
        firstn (Z.to_nat (i + 1)) xs = firstn (Z.to_nat i) xs ++ ((Znth i xs 0) :: nil)%list).
      { replace (i + 1) with (Z.succ i) by lia.
        rewrite Z2Nat.inj_succ by lia.
        unfold Znth.
        pose proof (@list_split_nth Z (Z.to_nat i) xs 0 Hilt) as Hsplit.
        rewrite Hsplit at 1.
        assert (Hflen : (length (firstn (Z.to_nat i) xs) = Z.to_nat i)%nat)
          by (apply firstn_length_le; lia).
        rewrite firstn_app, Hflen.
        rewrite (@firstn_all2 Z (S (Z.to_nat i)) (firstn (Z.to_nat i) xs)) by lia.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        rewrite firstn_cons, firstn_O.
        reflexivity. }
      rewrite Hdecomp.
      destruct PreH7 as [Hin Hmax].
      split.
      * apply in_or_app. right. left. reflexivity.
      * intros x Hx. apply in_app_or in Hx. destruct Hx as [HinL | HinR].
        -- specialize (Hmax x HinL). lia.
        -- destruct HinR as [Heq | []]. lia.
Qed.

Lemma proof_of_max_element_entail_wit_2_2_split_goal_1 : max_element_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_element_entail_wit_2_2 : max_element_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_35_prefix in *.
      assert (H0i : 0 <= i) by lia.
      assert (Hirange : 0 <= i < Zlength xs) by (rewrite Hlen; lia).
      assert (Hilt : (Z.to_nat i < length xs)%nat)
        by (rewrite Zlength_correct in Hirange; lia).
      assert (Hdecomp :
        firstn (Z.to_nat (i + 1)) xs = firstn (Z.to_nat i) xs ++ ((Znth i xs 0) :: nil)%list).
      { replace (i + 1) with (Z.succ i) by lia.
        rewrite Z2Nat.inj_succ by lia.
        unfold Znth.
        pose proof (@list_split_nth Z (Z.to_nat i) xs 0 Hilt) as Hsplit.
        rewrite Hsplit at 1.
        assert (Hflen : (length (firstn (Z.to_nat i) xs) = Z.to_nat i)%nat)
          by (apply firstn_length_le; lia).
        rewrite firstn_app, Hflen.
        rewrite (@firstn_all2 Z (S (Z.to_nat i)) (firstn (Z.to_nat i) xs)) by lia.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        rewrite firstn_cons, firstn_O.
        reflexivity. }
      rewrite Hdecomp.
      destruct PreH7 as [Hin Hmax].
      split.
      * apply in_or_app. left. exact Hin.
      * intros x Hx. apply in_app_or in Hx. destruct Hx as [HinL | HinR].
        -- specialize (Hmax x HinL). lia.
        -- destruct HinR as [Heq | []]. lia.
Qed.

Lemma proof_of_max_element_return_wit_1_split_goal_1 : max_element_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_element_return_wit_1 : max_element_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - dump_pre_spatial.
    assert (Hi : i = l_size_pre) by lia.
    unfold problem_35_spec, problem_35_prefix in *.
    assert (Hfn : firstn (Z.to_nat (Zlength xs)) xs = xs).
    { rewrite Zlength_correct. rewrite Nat2Z.id. apply firstn_all. }
    rewrite Hi in PreH6.
    rewrite <- Hlen in PreH6.
    rewrite Hfn in PreH6.
    exact PreH6.
Qed.

