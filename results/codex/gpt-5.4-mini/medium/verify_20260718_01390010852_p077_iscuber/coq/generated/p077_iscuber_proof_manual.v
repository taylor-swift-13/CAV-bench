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
From SimpleC.EE.CAV.verify_20260718_01390010852_p077_iscuber Require Import p077_iscuber_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p077_iscuber.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_2 : iscuber_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  - intros x [Hx0 Hx1].
    destruct (Z_lt_ge_dec x i) as [Hlt | Hge].
    + assert (Hx : 0 <= x < i) by lia.
      exact (PreH9 x Hx).
    + assert (x = i) by lia.
      subst x.
      rewrite PreH2 in PreH1.
      exact PreH1.
Qed.

Lemma proof_of_iscuber_return_wit_1 : iscuber_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  split.
  - intros Hcontra.
    exfalso.
    exact (Hcontra eq_refl).
  - intros [x Hx].
    destruct (Z_le_gt_dec 0 x) as [Hxnonneg | Hxneg].
    + assert (Hxlt : x < i).
      {
        assert (Hpow : x ^ 3 < i ^ 3) by
            (rewrite PreH2 in PreH1; rewrite Hx in PreH1; rewrite Z.abs_eq in PreH1 by lia; lia).
        assert (Hiff : x < i <-> x ^ 3 < i ^ 3) by (apply Z.pow_lt_mono_l_iff; lia).
        apply Hiff in Hpow.
        exact Hpow.
      }
      assert (Hcube : x * x * x = Zabs a_pre).
      {
        rewrite Hx.
        rewrite Z.abs_eq by nia.
        reflexivity.
      }
      exfalso.
      exact (PreH7 x (conj Hxnonneg Hxlt) Hcube).
    + assert (Hxpos : 0 <= - x) by lia.
      assert (Hxlt : - x < i).
      {
        assert (Hpow : (- x) ^ 3 < i ^ 3).
        {
          rewrite PreH2 in PreH1.
          rewrite Hx in PreH1.
          rewrite Z.abs_neq in PreH1 by lia.
          lia.
        }
        assert (Hiff : - x < i <-> (- x) ^ 3 < i ^ 3) by (apply Z.pow_lt_mono_l_iff; lia).
        apply Hiff in Hpow.
        exact Hpow.
      }
      assert (Hcube : (- x) * (- x) * (- x) = Zabs a_pre).
      {
        rewrite Hx.
        rewrite Z.abs_neq by nia.
        nia.
      }
      exfalso.
      exact (PreH7 (- x) (conj Hxpos Hxlt) Hcube).
Qed.

Lemma proof_of_iscuber_return_wit_2 : iscuber_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  split.
  - intros _.
    destruct (Z_le_gt_dec 0 a_pre) as [Ha_nonneg | Ha_neg].
    + exists i.
      symmetry.
      rewrite PreH1.
      rewrite PreH2.
      apply Z.abs_eq.
      lia.
    + exists (- i).
      assert (Hcube : (- i) * (- i) * (- i) = - (i * i * i)) by nia.
      rewrite Hcube.
      rewrite PreH1.
      rewrite PreH2.
      rewrite Z.abs_neq by nia.
      lia.
  - intros _.
    discriminate.
Qed.
