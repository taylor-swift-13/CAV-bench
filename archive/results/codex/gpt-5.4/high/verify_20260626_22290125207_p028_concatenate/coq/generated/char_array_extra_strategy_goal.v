Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
From SimpleC.SL Require Import SeparationLogic.

Definition char_array_extra_strategy1 : Prop := True.
Definition char_array_extra_strategy2 : Prop := True.
Definition char_array_extra_strategy3 : Prop := True.

Module Type char_array_extra_Strategy_Correct.
  Axiom char_array_extra_strategy1_correctness : char_array_extra_strategy1.
  Axiom char_array_extra_strategy2_correctness : char_array_extra_strategy2.
  Axiom char_array_extra_strategy3_correctness : char_array_extra_strategy3.
End char_array_extra_Strategy_Correct.
