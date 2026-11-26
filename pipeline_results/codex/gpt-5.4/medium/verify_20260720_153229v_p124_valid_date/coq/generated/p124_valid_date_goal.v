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
Require Import p124_valid_date.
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

(*----- Function p124_valid_date -----*)

Definition p124_valid_date_safety_wit_1 := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p124_valid_date_safety_wit_2 := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 10) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_3 := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = 10) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_4 := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) (i: Z) (len: Z) ,
  “ (len = 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ forall (k: Z) , ((((0 <= k) /\ (k < i)) /\ ((k = 2) \/ (k = 5))) -> ((Znth (k) (l) (0)) = 45)) ” 
  &&  “ forall (k_2: Z) , (((((0 <= k_2) /\ (k_2 < i)) /\ (k_2 <> 2)) /\ (k_2 <> 5)) -> (48 <= (Znth (k_2) (l) (0)))) ” 
  &&  “ forall (k_3: Z) , (((((0 <= k_3) /\ (k_3 < i)) /\ (k_3 <> 2)) /\ (k_3 <> 5)) -> ((Znth (k_3) (l) (0)) <= 57)) ”
  &&  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p124_valid_date_safety_wit_5 := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) (i: Z) (len: Z) ,
  “ (i >= 10) ” 
  &&  “ (len = 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ forall (k: Z) , ((((0 <= k) /\ (k < i)) /\ ((k = 2) \/ (k = 5))) -> ((Znth (k) (l) (0)) = 45)) ” 
  &&  “ forall (k_2: Z) , (((((0 <= k_2) /\ (k_2 < i)) /\ (k_2 <> 2)) /\ (k_2 <> 5)) -> (48 <= (Znth (k_2) (l) (0)))) ” 
  &&  “ forall (k_3: Z) , (((((0 <= k_3) /\ (k_3 < i)) /\ (k_3 <> 2)) /\ (k_3 <> 5)) -> ((Znth (k_3) (l) (0)) <= 57)) ”
  &&  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p124_valid_date_safety_wit_6 := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) (i: Z) (len: Z) ,
  “ (i < 10) ” 
  &&  “ (len = 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ forall (k: Z) , ((((0 <= k) /\ (k < i)) /\ ((k = 2) \/ (k = 5))) -> ((Znth (k) (l) (0)) = 45)) ” 
  &&  “ forall (k_2: Z) , (((((0 <= k_2) /\ (k_2 < i)) /\ (k_2 <> 2)) /\ (k_2 <> 5)) -> (48 <= (Znth (k_2) (l) (0)))) ” 
  &&  “ forall (k_3: Z) , (((((0 <= k_3) /\ (k_3 < i)) /\ (k_3 <> 2)) /\ (k_3 <> 5)) -> ((Znth (k_3) (l) (0)) <= 57)) ”
  &&  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p124_valid_date_entail_wit_1 := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = 10) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (retval = 10) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10) ” 
  &&  “ forall (k: Z) , ((((0 <= k) /\ (k < 0)) /\ ((k = 2) \/ (k = 5))) -> ((Znth (k) (l) (0)) = 45)) ” 
  &&  “ forall (k_2: Z) , (((((0 <= k_2) /\ (k_2 < 0)) /\ (k_2 <> 2)) /\ (k_2 <> 5)) -> (48 <= (Znth (k_2) (l) (0)))) ” 
  &&  “ forall (k_3: Z) , (((((0 <= k_3) /\ (k_3 < 0)) /\ (k_3 <> 2)) /\ (k_3 <> 5)) -> ((Znth (k_3) (l) (0)) <= 57)) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p124_valid_date_return_wit_1 := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 10) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (valid_date_result l 0 ) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p124_valid_date_partial_solve_wit_1_pure := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p124_valid_date_partial_solve_wit_1_aux := 
forall (date_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p124_valid_date_partial_solve_wit_1 := p124_valid_date_partial_solve_wit_1_pure -> p124_valid_date_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p124_valid_date_safety_wit_1 : p124_valid_date_safety_wit_1.
Axiom proof_of_p124_valid_date_safety_wit_2 : p124_valid_date_safety_wit_2.
Axiom proof_of_p124_valid_date_safety_wit_3 : p124_valid_date_safety_wit_3.
Axiom proof_of_p124_valid_date_safety_wit_4 : p124_valid_date_safety_wit_4.
Axiom proof_of_p124_valid_date_safety_wit_5 : p124_valid_date_safety_wit_5.
Axiom proof_of_p124_valid_date_safety_wit_6 : p124_valid_date_safety_wit_6.
Axiom proof_of_p124_valid_date_entail_wit_1 : p124_valid_date_entail_wit_1.
Axiom proof_of_p124_valid_date_return_wit_1 : p124_valid_date_return_wit_1.
Axiom proof_of_p124_valid_date_partial_solve_wit_1_pure : p124_valid_date_partial_solve_wit_1_pure.
Axiom proof_of_p124_valid_date_partial_solve_wit_1 : p124_valid_date_partial_solve_wit_1.

End VC_Correct.
