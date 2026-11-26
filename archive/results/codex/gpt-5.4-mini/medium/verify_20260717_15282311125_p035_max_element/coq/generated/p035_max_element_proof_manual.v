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
From SimpleC.EE.CAV.verify_20260717_15282311125_p035_max_element Require Import p035_max_element_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p035_max_element.
Local Open Scope sac.

Lemma proof_of_max_element_entail_wit_1 : max_element_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold problem_35_prefix.
      destruct xs as [|x xs'].
      * exfalso. apply PreH4. reflexivity.
      * simpl.
        split.
        { simpl. left. reflexivity. }
        { intros y Hy. simpl in Hy. destruct Hy as [Hy | []].
          - subst y. exact (Z.le_refl _).
        }
Qed.

Lemma proof_of_max_element_entail_wit_2_1 : max_element_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold problem_35_prefix in *.
      replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat by
        (rewrite Z2Nat.inj_add by lia; simpl; lia).
      assert (Hfirst :
        firstn (Z.to_nat i + 1) xs =
        firstn (Z.to_nat i) xs ++ cons (Znth i xs 0) nil).
      { assert (Hlen : Z.to_nat l_size_pre = length xs).
        { apply Nat2Z.inj.
          rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct.
          exact (eq_sym PreH5).
        }
        assert (Hni : (Z.to_nat i < length xs)%nat).
        { rewrite <- Hlen.
          apply Z2Nat.inj_lt; lia.
        }
        rewrite (list_split_nth _ (Z.to_nat i) xs 0) at 1 by exact Hni.
        rewrite firstn_app.
        assert (Hlen_prefix : length (firstn (Z.to_nat i) xs) = Z.to_nat i)
          by (rewrite length_firstn; lia).
        rewrite Hlen_prefix.
        replace (Z.to_nat i + 1 - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        rewrite firstn_all2 by (rewrite length_firstn; lia).
        simpl.
        reflexivity.
      }
      rewrite Hfirst.
      split.
      * apply in_or_app. right. simpl. left. reflexivity.
      * intros y Hy.
        apply in_app_or in Hy.
        destruct Hy as [Hy | Hy].
        -- apply PreH8 in Hy.
           lia.
        -- simpl in Hy.
           destruct Hy as [Hy | []].
           subst y.
           lia.
Qed.

Lemma proof_of_max_element_entail_wit_2_2 : max_element_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold problem_35_prefix in *.
      replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat by
        (rewrite Z2Nat.inj_add by lia; simpl; lia).
      assert (Hfirst :
        firstn (Z.to_nat i + 1) xs =
        firstn (Z.to_nat i) xs ++ cons (Znth i xs 0) nil).
      { assert (Hlen : Z.to_nat l_size_pre = length xs).
        { apply Nat2Z.inj.
          rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct.
          exact (eq_sym PreH5).
        }
        assert (Hni : (Z.to_nat i < length xs)%nat).
        { rewrite <- Hlen.
          apply Z2Nat.inj_lt; lia.
        }
        rewrite (list_split_nth _ (Z.to_nat i) xs 0) at 1 by exact Hni.
        rewrite firstn_app.
        assert (Hlen_prefix : length (firstn (Z.to_nat i) xs) = Z.to_nat i)
          by (rewrite length_firstn; lia).
        rewrite Hlen_prefix.
        replace (Z.to_nat i + 1 - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        rewrite firstn_all2 by (rewrite length_firstn; lia).
        simpl.
        reflexivity.
      }
      rewrite Hfirst.
      split.
      * apply in_or_app. left. exact (proj1 PreH8).
      * intros y Hy.
        apply in_app_or in Hy.
        destruct Hy as [Hy | Hy].
        -- apply PreH8 in Hy.
           lia.
        -- simpl in Hy.
           destruct Hy as [Hy | []].
           subst y.
           lia.
Qed.

Lemma proof_of_max_element_return_wit_1 : max_element_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  entailer!.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  unfold problem_35_spec, problem_35_prefix in *.
  assert (Hlen : Z.to_nat l_size_pre = length xs).
  { apply Nat2Z.inj.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    exact (eq_sym PreH4).
  }
  rewrite Hlen in PreH7.
  rewrite firstn_all2 in PreH7 by lia.
  exact PreH7.
Qed.
