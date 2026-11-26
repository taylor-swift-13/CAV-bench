Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
From SimpleC.SL Require Import SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_1515572969_p114_minSubArraySum Require Import long_array_strategy_goal.

Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Axiom long_array_strategy1_correctness : long_array_strategy1.
Axiom long_array_strategy2_correctness : long_array_strategy2.
Axiom long_array_strategy3_correctness : long_array_strategy3.
Axiom long_array_strategy4_correctness : long_array_strategy4.
Axiom long_array_strategy5_correctness : long_array_strategy5.
Axiom long_array_strategy6_correctness : long_array_strategy6.
Axiom long_array_strategy7_correctness : long_array_strategy7.
Axiom long_array_strategy8_correctness : long_array_strategy8.
Axiom long_array_strategy9_correctness : long_array_strategy9.
Axiom long_array_strategy10_correctness : long_array_strategy10.
Axiom long_array_strategy11_correctness : long_array_strategy11.
Axiom long_array_strategy12_correctness : long_array_strategy12.
