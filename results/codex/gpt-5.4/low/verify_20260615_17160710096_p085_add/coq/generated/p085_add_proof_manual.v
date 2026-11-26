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
From SimpleC.EE.CAV.verify_20260615_17160710096_p085_add Require Import p085_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p085_add.
Local Open Scope sac.

Lemma proof_of_p085_add_safety_wit_14 : p085_add_safety_wit_14.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  apply _derivable1_andp_intros.
  - apply (derivable1s_coq_prop_r
      ((s + Znth (i * 2 + 1) lv 0) <= INT_MAX)).
    match goal with
    | Hrange_spec : add_int_range lv |- _ =>
      pose proof (Hrange_spec i) as Hrange
    end.
    match goal with
    | Hnonneg_i : 0 <= i |- _ => specialize (Hrange Hnonneg_i)
    end.
    match goal with
    | Hlt_idx : i * 2 + 1 < lst_size_pre |- _ =>
        rewrite <- Hlen in Hlt_idx;
        assert (Hidx : 2 * i + 1 < Zlength lv) by lia
    end.
    specialize (Hrange Hidx).
    destruct Hrange as [_ [Hrange_low Hrange_high]].
    match goal with
    | Hsum : s = sum_even_at_odd_upto i lv |- _ => rewrite Hsum
    end.
    assert (Hmul : i * 2 + 1 = 2 * i + 1) by lia.
    rewrite Hmul.
    exact Hrange_high.
  - apply (derivable1s_coq_prop_r
      (INT_MIN <= (s + Znth (i * 2 + 1) lv 0))).
    match goal with
    | Hrange_spec : add_int_range lv |- _ =>
      pose proof (Hrange_spec i) as Hrange
    end.
    match goal with
    | Hnonneg_i : 0 <= i |- _ => specialize (Hrange Hnonneg_i)
    end.
    match goal with
    | Hlt_idx : i * 2 + 1 < lst_size_pre |- _ =>
        rewrite <- Hlen in Hlt_idx;
        assert (Hidx : 2 * i + 1 < Zlength lv) by lia
    end.
    specialize (Hrange Hidx).
    destruct Hrange as [_ [Hrange_low Hrange_high]].
    match goal with
    | Hsum : s = sum_even_at_odd_upto i lv |- _ => rewrite Hsum
    end.
    assert (Hmul : i * 2 + 1 = 2 * i + 1) by lia.
    rewrite Hmul.
    exact Hrange_low.
Qed.

Lemma proof_of_p085_add_entail_wit_1 : p085_add_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p085_add_entail_wit_2_1 : p085_add_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat apply _derivable1_andp_intros.
    + apply (derivable1s_coq_prop_r (0 <= lst_size_pre)).
      match goal with
      | Hpre : 0 <= lst_size_pre |- _ => exact Hpre
      end.
    + apply (derivable1s_coq_prop_r (lst_size_pre < INT_MAX)).
      match goal with
      | Hpre : lst_size_pre < INT_MAX |- _ => exact Hpre
      end.
    + apply (derivable1s_coq_prop_r (lst_size_pre = Zlength lv)).
      match goal with
      | Hpre : lst_size_pre = Zlength lv |- _ => exact Hpre
      end.
    + apply (derivable1s_coq_prop_r (0 <= i + 1)).
      lia.
    + apply (derivable1s_coq_prop_r (((i + 1) * 2) <= lst_size_pre)).
      lia.
    + apply (derivable1s_coq_prop_r (add_int_range lv)).
      match goal with
      | Hrange_spec : add_int_range lv |- _ => exact Hrange_spec
      end.
    + apply (derivable1s_coq_prop_r
        (s + Znth (i * 2 + 1) lv 0 = sum_even_at_odd_upto (i + 1) lv)).
      match goal with
      | Hsum : s = sum_even_at_odd_upto i lv |- _ =>
      unfold sum_even_at_odd_upto in Hsum |- * 
      end;
      rewrite Z2Nat.inj_add in |- * by lia.
      rewrite Nat.add_1_r.
      simpl.
      assert (Hi_nat : Z.of_nat (Z.to_nat i) = i) by lia.
      rewrite Hi_nat.
      assert (
        Hdouble :
          match i with
          | 0 => 0
          | Z.pos y' => Z.pos y'~0
          | Z.neg y' => Z.neg y'~0
          end = i * 2
      ).
      { destruct i; lia. }
      rewrite Hdouble.
      match goal with
      | Heven : Znth (i * 2 + 1) lv 0 % 2 = 0 |- _ => rewrite Heven
      end.
      match goal with
      | Hsum : s = sum_even_at_odd_upto_nat (Z.to_nat i) lv |- _ => rewrite <- Hsum
      end.
      reflexivity.
Qed.

Lemma proof_of_p085_add_entail_wit_2_2 : p085_add_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat apply _derivable1_andp_intros.
    + apply (derivable1s_coq_prop_r (0 <= lst_size_pre)).
      match goal with
      | Hpre : 0 <= lst_size_pre |- _ => exact Hpre
      end.
    + apply (derivable1s_coq_prop_r (lst_size_pre < INT_MAX)).
      match goal with
      | Hpre : lst_size_pre < INT_MAX |- _ => exact Hpre
      end.
    + apply (derivable1s_coq_prop_r (lst_size_pre = Zlength lv)).
      match goal with
      | Hpre : lst_size_pre = Zlength lv |- _ => exact Hpre
      end.
    + apply (derivable1s_coq_prop_r (0 <= i + 1)).
      lia.
    + apply (derivable1s_coq_prop_r (((i + 1) * 2) <= lst_size_pre)).
      lia.
    + apply (derivable1s_coq_prop_r (add_int_range lv)).
      match goal with
      | Hrange_spec : add_int_range lv |- _ => exact Hrange_spec
      end.
    + apply (derivable1s_coq_prop_r
        (s = sum_even_at_odd_upto (i + 1) lv)).
      match goal with
      | Hsum : s = sum_even_at_odd_upto i lv |- _ =>
      unfold sum_even_at_odd_upto in Hsum |- *
      end;
      rewrite Z2Nat.inj_add in |- * by lia.
      rewrite Nat.add_1_r.
      simpl.
      assert (Hi_nat : Z.of_nat (Z.to_nat i) = i) by lia.
      rewrite Hi_nat.
      assert (
        Hdouble :
          match i with
          | 0 => 0
          | Z.pos y' => Z.pos y'~0
          | Z.neg y' => Z.neg y'~0
          end = i * 2
      ).
      { destruct i; lia. }
      rewrite Hdouble.
      assert (Z.eqb (Znth (i * 2 + 1) lv 0 mod 2) 0 = false).
      {
        assert (Hmod : Znth (i * 2 + 1) lv 0 mod 2 <> 0).
        {
          intro Hzero.
          pose proof (Z.rem_mod_eq_0 (Znth (i * 2 + 1) lv 0) 2 ltac:(lia)) as Hrem_mod.
          match goal with
          | Hodd : Znth (i * 2 + 1) lv 0 % 2 <> 0 |- _ => apply Hodd
          end.
          apply (proj2 Hrem_mod).
          exact Hzero.
        }
        apply Z.eqb_neq.
        exact Hmod.
      }
      assert (Hrem : (Znth (i * 2 + 1) lv 0 % 2 =? 0) = false).
      {
        apply Z.eqb_neq.
        match goal with
        | Hodd : Znth (i * 2 + 1) lv 0 % 2 <> 0 |- _ => exact Hodd
        end.
      }
      rewrite Hrem.
      match goal with
      | Hsum : s = sum_even_at_odd_upto_nat (Z.to_nat i) lv |- _ => rewrite <- Hsum
      end.
      reflexivity.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - assert (HlenZ : Zlength lv = lst_size_pre) by exact Hlen.
    apply (derivable1s_coq_prop_r (problem_85_spec lv s)).
    unfold problem_85_spec.
    match goal with
    | Hsum : s = sum_even_at_odd_upto i lv |- _ => rewrite Hsum
    end.
    rewrite HlenZ.
    assert (2 * i <= Zlength lv < 2 * i + 2).
    {
      rewrite HlenZ.
      lia.
    }
    assert (Hz : lst_size_pre = 2 * i \/ lst_size_pre = 2 * i + 1) by lia.
    destruct Hz as [Hz | Hz].
    + rewrite Hz.
      assert (Hdiv : (2 * i) / 2 = i).
      {
        symmetry.
        apply Z.div_unique with (r := 0); lia.
      }
      rewrite Hdiv.
      reflexivity.
    + rewrite Hz.
      assert (Hdiv : (2 * i + 1) / 2 = i).
      {
        symmetry.
        apply Z.div_unique with (r := 1); lia.
      }
      rewrite Hdiv.
      reflexivity.
Qed.
