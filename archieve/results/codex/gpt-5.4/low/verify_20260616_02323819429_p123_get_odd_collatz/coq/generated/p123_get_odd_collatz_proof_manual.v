Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_02323819429_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_safety_wit_12 : p123_get_odd_collatz_safety_wit_12.
Proof.
  pre_process.
  unfold problem_123_pre in H1.
  destruct H1 as [_ Hsafe].
  unfold collatz_step_safe in Hsafe.
  specialize (Hsafe n output_l).
  assert (Hprefix_safe : odd_collatz_prefix n_pre n output_l -> 0 < n < INT_MAX /\ 0 < 3 * n + 1 < INT_MAX /\ (n <> 1 -> Zlength output_l < 1024) /\ (n mod 2 = 0 -> 0 < n / 2 < INT_MAX)).
  { exact Hsafe. }
  specialize (Hprefix_safe H9).
  destruct Hprefix_safe as [_ [Hnext _]].
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_safety_wit_13 : p123_get_odd_collatz_safety_wit_13.
Proof.
  pre_process.
  unfold problem_123_pre in H1.
  destruct H1 as [_ Hsafe].
  unfold collatz_step_safe in Hsafe.
  specialize (Hsafe n output_l).
  specialize (Hsafe H9).
  destruct Hsafe as [_ [Hnext _]].
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  pre_process.
  Exists (1 :: nil).
  split_pure_spatial.
  - sep_apply (IntArray.seg_single retval_2 0 1).
    replace (0 + 1) with 1 by lia.
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg retval_2 0 1 (1 :: nil)).
    cancel (IntArray.undef_seg retval_2 1 1024).
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; unfold problem_123_pre in H1; lia];
      try solve [dump_pre_spatial; reflexivity];
      try solve [dump_pre_spatial; simpl; reflexivity];
      try solve [dump_pre_spatial; apply odd_collatz_init; unfold problem_123_pre in H1; lia].
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_3 : p123_get_odd_collatz_entail_wit_3.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
    Show.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; reflexivity].
Qed.
