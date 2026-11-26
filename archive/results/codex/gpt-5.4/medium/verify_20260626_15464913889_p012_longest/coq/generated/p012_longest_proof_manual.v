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
From SimpleC.EE.CAV.verify_20260626_15464913889_p012_longest Require Import p012_longest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  right.
  intros.
  simpl.
  entailer!.
  apply longest_prefix_z_12_initial.
Qed.

Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  left.
  intros.
  Exists (strings_pre + i * sizeof(PTR)).
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Proof.
  right.
  intros.
  split.
  - dump_pre_spatial.
    pose proof (rows_well_formed_12_row rows strings_size_pre i PreH4 ltac:(lia))
      as [_ [_ [Hlt _]]].
    exact Hlt.
  - split.
    + dump_pre_spatial.
      pose proof (rows_well_formed_12_row rows strings_size_pre i PreH4 ltac:(lia))
        as [_ [Hvalid _]].
      exact Hvalid.
    + cancel.
Qed.

Lemma proof_of_longest_entail_wit_4 : longest_entail_wit_4.
Proof.
  right.
  intros.
  split.
  - dump_pre_spatial.
    unfold row_len_z_12.
    assumption.
  - cancel.
Qed.

Lemma proof_of_longest_entail_wit_5_1 : longest_entail_wit_5_1.
Proof.
  right.
  intros.
  split.
  - dump_pre_spatial.
    eapply longest_prefix_z_12_step_update; eauto; lia.
  - cancel.
Qed.

Lemma proof_of_longest_entail_wit_5_2 : longest_entail_wit_5_2.
Proof.
  right.
  intros.
  split.
  - dump_pre_spatial.
    eapply longest_prefix_z_12_step_keep; eauto; lia.
  - cancel.
Qed.

Lemma proof_of_longest_entail_wit_6 : longest_entail_wit_6.
Proof.
  left.
  intros.
  pose proof (longest_prefix_z_12_nonempty_bounds rows i best_idx best PreH8 ltac:(lia)) as Hb.
  Exists (strings_pre + best_idx * sizeof(PTR)).
  entailer!.
  eapply longest_prefix_z_12_final_spec; eauto; lia.
Qed.

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  left.
  entailer!.
  eapply problem_12_spec_none_z_intro.
  lia.
Qed.

Lemma proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Proof.
  left.
  intros.
  entailer!.
Qed.
