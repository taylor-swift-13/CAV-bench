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
From SimpleC.EE.CAV.verify_20260623_04014229215_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_19 : p018_how_many_times_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p018_how_many_times_safety_wit_21 : p018_how_many_times_safety_wit_21.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p018_how_many_times_safety_wit_22 : p018_how_many_times_safety_wit_22.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  split_pures.
  { dump_pre_spatial. exact H15. }
  { dump_pre_spatial. exact H16. }
  { admit. }
  dump_pre_spatial. sep_eexists; [sep_eexists|]; sep_split.
  - cancel frame_rule.
  - cancel frame_rule.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  split_pures.
  { dump_pre_spatial. exact H12. }
  { dump_pre_spatial. exact H13. }
  { admit. }
  dump_pre_spatial. sep_eexists; [sep_eexists|]; sep_split.
  - cancel frame_rule.
  - cancel frame_rule.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  split_pures.
  { dump_pre_spatial. exact H11. }
  { dump_pre_spatial. exact H12. }
  { admit. }
  dump_pre_spatial. sep_eexists; [sep_eexists|]; sep_split.
  - cancel frame_rule.
  - cancel frame_rule.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  split_pures.
  { dump_pre_spatial. exact H11. }
  { dump_pre_spatial. exact H12. }
  { admit. }
  dump_pre_spatial. sep_eexists; [sep_eexists|]; sep_split.
  - cancel frame_rule.
  - cancel frame_rule.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  1-13: try (dump_pre_spatial; lia).
  { dump_pre_spatial. rewrite H3, H0. unfold count_matches_upto. simpl. lia. }
  dump_pre_spatial. sep_eexists; [sep_eexists|]; sep_split.
  - cancel frame_rule.
  - cancel frame_rule.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  split_pures.
  1-11: try (dump_pre_spatial; lia).
  { admit. }
  dump_pre_spatial. sep_eexists; [sep_eexists|]; sep_split.
  - cancel frame_rule.
  - cancel frame_rule.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  split_pures.
  1-11: try (dump_pre_spatial; lia).
  { admit. }
  dump_pre_spatial. sep_eexists; [sep_eexists|]; sep_split.
  - cancel frame_rule.
  - cancel frame_rule.
Qed.
