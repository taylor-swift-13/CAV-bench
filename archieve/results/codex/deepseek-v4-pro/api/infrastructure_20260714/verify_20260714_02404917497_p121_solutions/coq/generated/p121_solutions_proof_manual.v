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
From SimpleC.EE.CAV.verify_20260714_02404917497_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Local Open Scope sac.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - apply dump_spatial_left.
    assert (Hcond1 : 0 <= i) by exact H1.
    assert (Hcond2 : 2 * i < Zlength lv) by (rewrite <- H4; lia).
    pose proof (H6 i Hcond1 Hcond2) as [Hrange1 Hrange2].
    rewrite <- H5 in Hrange2.
    exact Hrange2.
  - apply dump_spatial_left.
    assert (Hcond1 : 0 <= i) by exact H1.
    assert (Hcond2 : 2 * i < Zlength lv) by (rewrite <- H4; lia).
    pose proof (H6 i Hcond1 Hcond2) as [Hrange1 Hrange2].
    rewrite <- H5 in Hrange1.
    exact Hrange1.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold sum_odd_at_even_upto.
      rewrite Z2Nat.inj_0.
      reflexivity.
    + dump_pre_spatial. exact H2.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      rewrite H5.
      unfold sum_odd_at_even_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Znth_Znth.
      rewrite H.
      unfold Z.eqb.
      rewrite Z.eqb_refl.
      lia.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      rewrite H5.
      unfold sum_odd_at_even_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Znth_Znth.
      destruct (Z.eqb (Z.rem (Znth (i * 2) lv 0) 2) 1) eqn:Heq.
      * exfalso. apply Z.eqb_eq in Heq. apply H. exact Heq.
      * reflexivity.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial.
      unfold problem_121_spec.
      rewrite H3.
      rewrite H4.
      f_equal.
      unfold sum_odd_at_even_upto.
      assert (Hi_nonneg : 0 <= i) by (dump_pre_spatial; lia).
      rewrite (Z2Nat.id i) by lia.
      rewrite (Z2Nat.id lst_size_pre) by (dump_pre_spatial; lia).
      assert (Hlen : Zlength lv = Z.of_nat (Z.to_nat lst_size_pre)).
      { rewrite Z2Nat.id by (dump_pre_spatial; lia). rewrite H3. reflexivity. }
      rewrite Hlen.
      assert (Hbound : (2 * Z.of_nat (Z.to_nat i) >= Z.of_nat (Z.to_nat lst_size_pre))%Z).
      { dump_pre_spatial. rewrite !Z2Nat.id by lia. lia. }
      assert (Hbound2 : (2 * Z.of_nat (Z.to_nat i) <= Z.of_nat (Z.to_nat lst_size_pre) + 1)%Z).
      { dump_pre_spatial. rewrite !Z2Nat.id by lia. lia. }
      clear -Hbound Hbound2.
      remember (Z.to_nat i) as ni.
      remember (Z.to_nat lst_size_pre) as ns.
      generalize dependent lv.
      induction ni; intros lv.
      - simpl. reflexivity.
      - destruct ns.
        + simpl. reflexivity.
        + simpl.
          rewrite Znth_Znth.
          destruct (Z.eqb (Z.rem (Znth (2 * Z.of_nat ni) lv 0) 2) 1) eqn:Heq; try lia.
          apply IHni.
          lia.
          lia.
Qed.
