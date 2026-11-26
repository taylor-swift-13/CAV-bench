Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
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
From SimpleC.EE.CAV.verify_20260717_0042427930_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

Lemma t : largest_prime_factor_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with H : lpf_inv _ _ _ |- _ => unfold lpf_inv in H; destruct H as [Hn [Hmod [Hp1 [Hp2 Hq]]]] end.
      assert (Hii : i * i <= n).
      { assert (Hqr : n = i * (n ÷ i) + Z.rem n i) by (apply Z.quot_rem; lia).
        assert (Hrem : 0 <= Z.rem n i < i).
        { split.
          - apply Z.rem_nonneg; lia.
          - assert (Z.abs (Z.rem n i) < Z.abs i) by (apply Z.rem_bound_abs; lia).
            rewrite Z.abs_eq in * by (try apply Z.rem_nonneg; lia).
            rewrite Z.abs_eq in * by lia.
            lia. }
        nia. }
      assert (i <= 46340) by nia.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with H : lpf_inv _ _ _ |- _ => unfold lpf_inv in H; destruct H as [Hn [Hmod [Hp1 [Hp2 Hq]]]] end.
      unfold lpf_while_inv.
      assert (Hii : i * i <= n).
      { assert (Hqr : n = i * (n ÷ i) + Z.rem n i) by (apply Z.quot_rem; lia).
        assert (Hrem : 0 <= Z.rem n i < i).
        { split.
          - apply Z.rem_nonneg; lia.
          - assert (Z.abs (Z.rem n i) < Z.abs i) by (apply Z.rem_bound_abs; lia).
            rewrite Z.abs_eq in * by (try apply Z.rem_nonneg; lia).
            rewrite Z.abs_eq in * by lia.
            lia. }
        nia. }
      repeat split.
      * assert (i <= INT_MAX - 1) by nia. lia.
      * lia.
      * nia.
      * lia.
      * intros; apply Hp1; auto.
      * intros; apply Hp2; auto.
      * intros; apply Hq; auto; lia.
Abort.
