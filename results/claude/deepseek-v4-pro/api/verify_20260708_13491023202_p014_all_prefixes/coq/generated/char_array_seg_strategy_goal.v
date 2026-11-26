Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Definition char_array_seg_strategy31 := True.
Definition char_array_seg_strategy32 := True.
Definition char_array_seg_strategy33 := True.
Definition char_array_seg_strategy34 := True.
Definition char_array_seg_strategy35 := True.
Definition char_array_seg_strategy36 := True.
Definition char_array_seg_strategy37 := True.
Definition char_array_seg_strategy38 := True.
Definition char_array_seg_strategy39 := True.
Definition char_array_seg_strategy40 := True.
Definition char_array_seg_strategy41 := True.

Module Type char_array_seg_Strategy_Correct.
  Axiom char_array_seg_strategy31_correctness : char_array_seg_strategy31.
  Axiom char_array_seg_strategy32_correctness : char_array_seg_strategy32.
  Axiom char_array_seg_strategy33_correctness : char_array_seg_strategy33.
  Axiom char_array_seg_strategy34_correctness : char_array_seg_strategy34.
  Axiom char_array_seg_strategy35_correctness : char_array_seg_strategy35.
  Axiom char_array_seg_strategy36_correctness : char_array_seg_strategy36.
  Axiom char_array_seg_strategy37_correctness : char_array_seg_strategy37.
  Axiom char_array_seg_strategy38_correctness : char_array_seg_strategy38.
  Axiom char_array_seg_strategy39_correctness : char_array_seg_strategy39.
  Axiom char_array_seg_strategy40_correctness : char_array_seg_strategy40.
  Axiom char_array_seg_strategy41_correctness : char_array_seg_strategy41.
End char_array_seg_Strategy_Correct.
