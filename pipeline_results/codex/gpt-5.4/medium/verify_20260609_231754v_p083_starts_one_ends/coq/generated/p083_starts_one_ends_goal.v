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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p083_starts_one_ends -----*)

Definition p083_starts_one_ends_safety_wit_1 := 
forall (n_pre: Z) ,
  “ (problem_83_pre n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_2 := 
forall (n_pre: Z) ,
  “ (n_pre < 1) ” 
  &&  “ (problem_83_pre n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p083_starts_one_ends_safety_wit_3 := 
forall (n_pre: Z) ,
  “ (n_pre >= 1) ” 
  &&  “ (problem_83_pre n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_4 := 
forall (n_pre: Z) ,
  “ (n_pre = 1) ” 
  &&  “ (n_pre >= 1) ” 
  &&  “ (problem_83_pre n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_5 := 
forall (n_pre: Z) ,
  “ (n_pre <> 1) ” 
  &&  “ (n_pre >= 1) ” 
  &&  “ (problem_83_pre n_pre ) ”
  &&  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (18 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 18) ”
.

Definition p083_starts_one_ends_safety_wit_6 := 
forall (n_pre: Z) ,
  “ (n_pre <> 1) ” 
  &&  “ (n_pre >= 1) ” 
  &&  “ (problem_83_pre n_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 18)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p083_starts_one_ends_safety_wit_7 := 
forall (n_pre: Z) (out: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (problem_83_pre n_pre ) ” 
  &&  “ (problem_83_spec i out ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_8 := 
forall (n_pre: Z) (out: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (problem_83_pre n_pre ) ” 
  &&  “ (problem_83_spec i out ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_9 := 
forall (n_pre: Z) (out: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (problem_83_pre n_pre ) ” 
  &&  “ (problem_83_spec i out ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_entail_wit_1 := 
forall (n_pre: Z) ,
  “ (n_pre <> 1) ” 
  &&  “ (n_pre >= 1) ” 
  &&  “ (problem_83_pre n_pre ) ”
  &&  emp
|--
  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (problem_83_pre n_pre ) ” 
  &&  “ (problem_83_spec 2 18 ) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2 := 
forall (n_pre: Z) (out: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (problem_83_pre n_pre ) ” 
  &&  “ (problem_83_spec i out ) ”
  &&  emp
|--
  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (problem_83_pre n_pre ) ” 
  &&  “ (problem_83_spec (i + 1 ) (out * 10 ) ) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_1 := 
forall (n_pre: Z) (out: Z) (i: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (problem_83_pre n_pre ) ” 
  &&  “ (problem_83_spec i out ) ”
  &&  emp
|--
  “ (problem_83_spec n_pre out ) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_2 := 
forall (n_pre: Z) ,
  “ (n_pre = 1) ” 
  &&  “ (n_pre >= 1) ” 
  &&  “ (problem_83_pre n_pre ) ”
  &&  emp
|--
  “ (problem_83_spec n_pre 1 ) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_3 := 
forall (n_pre: Z) ,
  “ (n_pre < 1) ” 
  &&  “ (problem_83_pre n_pre ) ”
  &&  emp
|--
  “ (problem_83_spec n_pre 0 ) ”
  &&  emp
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p083_starts_one_ends_safety_wit_1 : p083_starts_one_ends_safety_wit_1.
Axiom proof_of_p083_starts_one_ends_safety_wit_2 : p083_starts_one_ends_safety_wit_2.
Axiom proof_of_p083_starts_one_ends_safety_wit_3 : p083_starts_one_ends_safety_wit_3.
Axiom proof_of_p083_starts_one_ends_safety_wit_4 : p083_starts_one_ends_safety_wit_4.
Axiom proof_of_p083_starts_one_ends_safety_wit_5 : p083_starts_one_ends_safety_wit_5.
Axiom proof_of_p083_starts_one_ends_safety_wit_6 : p083_starts_one_ends_safety_wit_6.
Axiom proof_of_p083_starts_one_ends_safety_wit_7 : p083_starts_one_ends_safety_wit_7.
Axiom proof_of_p083_starts_one_ends_safety_wit_8 : p083_starts_one_ends_safety_wit_8.
Axiom proof_of_p083_starts_one_ends_safety_wit_9 : p083_starts_one_ends_safety_wit_9.
Axiom proof_of_p083_starts_one_ends_entail_wit_1 : p083_starts_one_ends_entail_wit_1.
Axiom proof_of_p083_starts_one_ends_entail_wit_2 : p083_starts_one_ends_entail_wit_2.
Axiom proof_of_p083_starts_one_ends_return_wit_1 : p083_starts_one_ends_return_wit_1.
Axiom proof_of_p083_starts_one_ends_return_wit_2 : p083_starts_one_ends_return_wit_2.
Axiom proof_of_p083_starts_one_ends_return_wit_3 : p083_starts_one_ends_return_wit_3.

End VC_Correct.
