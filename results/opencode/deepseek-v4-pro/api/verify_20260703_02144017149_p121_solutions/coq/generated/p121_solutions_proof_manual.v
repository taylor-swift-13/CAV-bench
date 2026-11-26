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
From SimpleC.EE.CAV.verify_20260703_02144017149_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Require Import p121_solutions_lib.
Local Open Scope sac.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  rewrite H3 in H0.
  rewrite Z.mul_comm in H0.
  split_pures.
  - dump_pre_spatial.
    specialize (H5 i H1 H0).
    destruct H5 as [H5a H5b].
    rewrite <- H6 in H5b.
    rewrite Z.mul_comm in H5b.
    destruct H5b as [_ Hub].
    exact Hub.
  - dump_pre_spatial.
    specialize (H5 i H1 H0).
    destruct H5 as [H5a H5b].
    rewrite <- H6 in H5b.
    rewrite Z.mul_comm in H5b.
    destruct H5b as [Hlb _].
    exact Hlb.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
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
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      assert (Hrem : Z.rem (Znth (2 * i) lv 0) 2 = 1).
      { rewrite Z.mul_comm. exact H. }
      pose proof (sum_odd_at_even_upto_S_odd i lv H1 Hrem) as Heq.
      asrt_simpl_pure.
      rewrite Heq.
      rewrite H6.
      rewrite (Z.mul_comm i 2).
      reflexivity.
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
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      assert (Hrem : Z.rem (Znth (2 * i) lv 0) 2 <> 1).
      { rewrite Z.mul_comm. exact H. }
      pose proof (sum_odd_at_even_upto_S_not_odd i lv H1 Hrem) as Heq.
      rewrite Heq.
      asrt_simpl_pure.
      apply H6.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    asrt_simpl_pure.
    unfold problem_121_spec.
    rewrite sum_odd_at_even_upto_stable.
    + rewrite H6. reflexivity.
    + exact H1.
    + rewrite H3. lia.
Qed.
