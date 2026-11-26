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
From SimpleC.EE.CAV.verify_20260618_01210713136_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p080_is_happy__vc_proving_subagent_tmp_lib.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  unfold p080_is_happy.problem_80_spec, string_bridge.bool_of.
  entailer!.
  simpl.
  left.
  lia.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  subst retval.
  unfold p080_is_happy.problem_80_spec, string_bridge.bool_of.
  entailer!.
  simpl.
  right.
  exists 0.
  repeat split; try lia.
  left.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  exact H.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  exact H.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_3 : p080_is_happy_entail_wit_3.
Proof.
  pre_process.
  subst retval.
  entailer!.
  unfold p080_is_happy.happy_adjacent.
  simpl.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  intro Heq.
  apply H.
  symmetry.
  exact Heq.
  unfold p080_is_happy.happy_prefix.
  intros k Hk.
  lia.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_4 : p080_is_happy_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold p080_is_happy.problem_80_spec, string_bridge.bool_of.
  simpl.
  right.
  exists (i - 2).
  repeat split; try lia.
  right. right.
  replace (i - 2 + 2) with i by lia.
  replace (i - 2 + 1) with (i - 1) by lia.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  symmetry.
  exact H.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  exact H.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_5 : p080_is_happy_entail_wit_5.
Proof.
  pre_process.
  entailer!.
  unfold p080_is_happy.problem_80_spec, string_bridge.bool_of.
  simpl.
  right.
  exists (i - 2).
  repeat split; try lia.
  right. left.
  replace (i - 2 + 2) with i by lia.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  symmetry.
  exact H.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  exact H.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_6 : p080_is_happy_entail_wit_6.
Proof.
  pre_process.
  entailer!.
  unfold p080_is_happy.happy_adjacent.
  simpl.
  replace (i + 1 - 1) with i by lia.
  replace (i + 1 - 2) with (i - 1) by lia.
  rewrite app_Znth1 in H0 by lia.
  rewrite app_Znth1 in H0 by lia.
  exact H0.
  unfold p080_is_happy.happy_prefix.
  intros k Hk.
  assert (k < i \/ k = i) as Hcase by lia.
  destruct Hcase as [Hlt | Heq].
  - apply H9.
    lia.
  - subst k.
    unfold p080_is_happy.happy_window_end.
    repeat split.
    + rewrite app_Znth1 in H0 by lia.
      rewrite app_Znth1 in H0 by lia.
      exact H0.
    + rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      exact H.
    + unfold p080_is_happy.happy_adjacent in H10.
      simpl in H10.
      exact H10.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_7 : p080_is_happy_entail_wit_7.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  pose proof H7 as Hprefix.
  entailer!.
  unfold p080_is_happy.problem_80_spec, string_bridge.bool_of.
  simpl.
  split; [lia|].
  intros j Hj Hj2.
  specialize (Hprefix (j + 2)).
  assert (2 <= j + 2 < len) by lia.
  specialize (Hprefix H10).
  unfold p080_is_happy.happy_window_end in Hprefix.
  replace (j + 2 - 1) with (j + 1) in Hprefix by lia.
  replace (j + 2 - 2) with j in Hprefix by lia.
  tauto.
  exact H7.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
Qed.
