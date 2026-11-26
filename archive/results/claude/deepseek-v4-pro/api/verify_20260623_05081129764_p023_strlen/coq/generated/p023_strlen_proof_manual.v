Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260623_05081129764_p023_strlen Require Import p023_strlen_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p023_strlen.
Local Open Scope sac.

Lemma proof_of_p023_strlen_entail_wit_2 : p023_strlen_entail_wit_2.
Proof.
  pre_process.
  assert (Hi_lt_n: i < n). {
    assert (Hnth_n: Znth n (l ++ 0 :: nil) 0 = 0). {
      assert (Hge: n >= Zlength l) by (rewrite H2; lia).
      rewrite (app_Znth2 0 l (0 :: nil) n Hge).
      rewrite H2; replace (n - n) with 0 by lia; simpl; reflexivity.
    }
    assert (Hi_ne_n: i <> n). {
      intro Heq; subst i.
      rewrite Hnth_n in H.
      destruct (H eq_refl).
    }
    lia.
  }
  assert (Hi_range: 0 <= i < Zlength l) by (rewrite H2; lia).
  assert (Hznth_l: Znth i l 0 <> 0). {
    rewrite <- (app_Znth1 0 l (0 :: nil) i Hi_range).
    exact H.
  }
  assert (Hforall_k: forall k, 0 <= k < i+1 -> Znth k l 0 <> 0). {
    intros k [Hk0 Hk_i1].
    destruct (Z.eq_dec k i).
    - subst k; exact Hznth_l.
    - apply H5; lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact Hforall_k.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq_n: i = n). {
    assert (Hnth_n: Znth n (l ++ 0 :: nil) 0 = 0). {
      assert (Hge: n >= Zlength l) by (rewrite H2; lia).
      rewrite (app_Znth2 0 l (0 :: nil) n Hge).
      rewrite H2; replace (n - n) with 0 by lia; simpl; reflexivity.
    }
    destruct (Z.le_gt_cases i n) as [Hle | Hgt].
    - destruct (Z.eq_dec i n) as [Heq | Hne].
      + exact Heq.
      + assert (Hi_lt_n: i < n) by lia.
        assert (Hi_range: 0 <= i < Zlength l) by (rewrite H2; lia).
        assert (Znth i l 0 <> 0). {
          unfold problem_23_pre in H4; apply H4; rewrite H2; lia.
        }
        rewrite (app_Znth1 0 l (0 :: nil) i Hi_range) in H.
        exact (H7 H).
    - lia.
  }
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      unfold problem_23_spec; rewrite H2; reflexivity.
Qed. 

