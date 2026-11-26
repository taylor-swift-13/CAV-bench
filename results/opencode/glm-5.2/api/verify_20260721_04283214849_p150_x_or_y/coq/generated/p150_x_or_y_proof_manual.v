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
From SimpleC.EE.CAV.verify_20260721_04283214849_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Require Import SimpleC.EE.CAV.verify_20260721_04283214849_p150_x_or_y.p150_x_or_y_lib.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_9 : p150_x_or_y_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  + dump_pre_spatial.
    assert (Hii : i * i <= n_pre) by (apply div_le_self_mul; [lia | lia | assumption]).
    nia.
  + dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_10 : p150_x_or_y_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  + dump_pre_spatial.
    assert (Hii : i * i <= n_pre) by (apply div_le_self_mul; [lia | lia | assumption]).
    nia.
  + dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      left. split.
      * reflexivity.
      * unfold NoDivisorBelow. intros d Hd2 Hdl. lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + right. split; [reflexivity |].
      apply (isp_step_found n_pre isp i); assumption.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      apply (isp_step_skip n_pre isp i); assumption.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_150_spec.
    split.
    + intro Hprime.
      unfold IspState in H7.
      destruct H7 as [[Hisp Hnd] | [Hisp Hhd]].
      * exfalso. rewrite Hisp in H8. lia.
      * destruct Hhd as [Hd2 [Hdlt [Hdlt2 Hdvd]]].
        apply (proper_divisor_not_prime n_pre Hd2 Hdlt Hdlt2 Hdvd) in Hprime.
        contradiction.
    + intro. reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_150_spec.
    split.
    + intro. reflexivity.
    + intro Hnprime.
      unfold IspState in H7.
      destruct H7 as [[Hisp Hnd] | [Hisp Hhd]].
      * exfalso. apply Hnprime.
        assert (Hn2 : 2 <= n_pre) by lia.
        apply (no_divisor_sqrt_prime n_pre Hn2).
        intros d Hd2 Hdd.
        apply (Hnd d Hd2).
        assert (Hn0 : 0 <= n_pre) by lia.
        assert (Hi0 : 0 < i) by lia.
        assert (Hii : i * i > n_pre) by (apply (quot_gt_implies_mul_gt n_pre i Hn0 Hi0); exact H).
        nia.
      * exfalso. rewrite Hisp in H8. lia.
Qed.
