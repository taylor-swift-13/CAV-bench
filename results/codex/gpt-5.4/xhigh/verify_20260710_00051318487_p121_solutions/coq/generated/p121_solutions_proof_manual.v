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
From SimpleC.EE.CAV.verify_20260710_00051318487_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260710_00051318487_p121_solutions.deps Require Import p121_solutions.
Local Open Scope sac.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite H9.
    assert (Hlt : 2 * i < Zlength lv) by lia.
    specialize (H5 i H6 Hlt).
    destruct H5 as [_ H5].
    replace (i * 2) with (2 * i) by lia.
    lia.
  - dump_pre_spatial.
    rewrite H9.
    assert (Hlt : 2 * i < Zlength lv) by lia.
    specialize (H5 i H6 Hlt).
    destruct H5 as [_ H5].
    replace (i * 2) with (2 * i) by lia.
    lia.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H9.
      unfold sum_odd_at_even_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      replace
        match i with
        | 0 => 0
        | Z.pos y' => Z.pos y'~0
        | Z.neg y' => Z.neg y'~0
        end
      with (2 * i).
      2: {
        destruct i; simpl; reflexivity.
      }
      replace (2 * i) with (i * 2) by lia.
      rewrite H.
      reflexivity.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H9.
      unfold sum_odd_at_even_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      replace
        match i with
        | 0 => 0
        | Z.pos y' => Z.pos y'~0
        | Z.neg y' => Z.neg y'~0
        end
      with (2 * i).
      2: {
        destruct i; simpl; reflexivity.
      }
      replace (2 * i) with (i * 2) by lia.
      apply Z.eqb_neq in H.
      rewrite H.
      reflexivity.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_121_spec.
    rewrite H8.
    assert (Hstep : forall j,
      0 <= j ->
      2 * j >= Zlength lv ->
      sum_odd_at_even_upto (j + 1) lv = sum_odd_at_even_upto j lv).
    {
      intros j Hj Hbound.
      unfold sum_odd_at_even_upto.
      replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      replace
        match j with
        | 0 => 0
        | Z.pos y' => Z.pos y'~0
        | Z.neg y' => Z.neg y'~0
        end
      with (2 * j).
      2: {
        destruct j; simpl; reflexivity.
      }
      assert (HZnth : Znth (2 * j) lv 0 = 0).
      {
        unfold Znth.
        apply nth_overflow.
        apply Nat2Z.inj_le.
        rewrite <- Zlength_correct.
        rewrite Z2Nat.id by lia.
        lia.
      }
      rewrite HZnth.
      simpl.
      reflexivity.
    }
    assert (Hsat : forall j,
      i <= j ->
      sum_odd_at_even_upto j lv = sum_odd_at_even_upto i lv).
    {
      intros j Hij.
      remember (Z.to_nat (j - i)) as n eqn:Heqn.
      assert (Hrepr : j = i + Z.of_nat n) by (subst n; lia).
      subst j.
      clear Heqn.
      induction n as [|n IH].
      - replace (i + Z.of_nat 0) with i by lia.
        reflexivity.
      - replace (i + Z.of_nat (S n)) with ((i + Z.of_nat n) + 1) by lia.
        replace
          (sum_odd_at_even_upto ((i + Z.of_nat n) + 1) lv)
          with (sum_odd_at_even_upto (i + Z.of_nat n) lv).
        2: {
          symmetry.
          apply Hstep; lia.
        }
        apply IH.
        lia.
    }
    symmetry.
    apply Hsat.
    lia.
Qed.
