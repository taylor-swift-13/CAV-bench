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
From SimpleC.EE.CAV.verify_20260613_1850176010_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Require Import p056_correct_bracketing_lib.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (Zlength l + 1) (l ++ 0 :: nil)).
    cancel ((&("n")) # Int |-> Zlength l).
  - split_pures.
    all: dump_pre_spatial.
    all: try (unfold angle_level_upto, angle_level_upto_nat; simpl; reflexivity);
        try (unfold angle_nonnegative_prefix; intros; lia);
        try tauto; try lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (0 <= i < Zlength l) as Hb by lia.
  pose proof (Znth_app_l l (0 :: nil) i 0 Hb) as Hnth.
  pose proof (Forall_problem_56_char l i H10 Hb) as Hchar.
  rewrite Hnth in *.
  destruct Hchar; try contradiction.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (0 <= i < Zlength l) as Hb by lia.
  pose proof (Znth_app_l l (0 :: nil) i 0 Hb) as Hnth.
  rewrite Hnth in *.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try tauto; try lia.
    + rewrite angle_level_upto_S by lia.
      rewrite H0.
      rewrite angle_delta_62.
      lia.
    + rewrite angle_nonnegative_prefix_S by lia.
      split.
      * tauto.
      * rewrite angle_level_upto_S by lia.
        rewrite H0.
        rewrite angle_delta_62.
        lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (0 <= i < Zlength l) as Hb by lia.
  pose proof (Znth_app_l l (0 :: nil) i 0 Hb) as Hnth.
  rewrite Hnth in *.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try tauto; try lia.
    + rewrite angle_level_upto_S by lia.
      rewrite H0.
      rewrite angle_delta_60.
      lia.
    + rewrite angle_nonnegative_prefix_S by lia.
      split.
      * tauto.
      * rewrite angle_level_upto_S by lia.
        rewrite H0.
        rewrite angle_delta_60.
        lia.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (i = Zlength l) by lia.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (Zlength l + 1) (l ++ 0 :: nil)).
  - split_pures.
    + intros k Hk z Hz; pose proof (Forall_problem_56_char l z H8 Hz) as Hc; lia.
    + unfold problem_56_spec, bool_of, angle_balanced.
      rewrite Z.eqb_refl.
      simpl.
      split; [intros _; split; [symmetry; assumption | assumption] | intros; trivial].
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (i = Zlength l) by lia.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (Zlength l + 1) (l ++ 0 :: nil)).
  - split_pures.
    + intros k Hk z Hz; pose proof (Forall_problem_56_char l z H8 Hz) as Hc; lia.
    + unfold problem_56_spec, bool_of, angle_balanced.
      split; intros Habs; try discriminate.
      destruct Habs as [Hbal Hnn].
      congruence.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (0 <= i < Zlength l) as Hb by lia.
  pose proof (Znth_app_l l (0 :: nil) i 0 Hb) as Hnth.
  rewrite Hnth in *.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + intros k Hk z Hz; rewrite <- H5 in Hz; pose proof (Forall_problem_56_char l z H10 Hz) as Hc; lia.
    + unfold problem_56_spec, bool_of, angle_balanced.
      split; intros Habs; try discriminate.
      destruct Habs as [Hbal Hnn].
      unfold angle_nonnegative_prefix in Hnn.
      assert (0 <= angle_level_upto (i + 1) l) as Hpos by (apply Hnn; lia).
      assert (angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)) as Heq by (apply angle_level_upto_S; lia).
      rewrite Heq in Hpos.
      rewrite H0 in Hpos.
      rewrite angle_delta_62 in Hpos.
      lia.
Qed.
