Require Import SimpleC.EE.CAV.verify_20260705_19241530951_p036_fizz_buzz.p036_fizz_buzz_goal.
Require Import SimpleC.EE.CAV.verify_20260705_19241530951_p036_fizz_buzz.p036_fizz_buzz_proof_auto.
Require Import SimpleC.EE.CAV.verify_20260705_19241530951_p036_fizz_buzz.p036_fizz_buzz_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p036_fizz_buzz_proof_auto.
  Include p036_fizz_buzz_proof_manual.
End VC_Correctness.
