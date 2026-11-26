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
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p022_filter_integers -----*)

Definition p022_filter_integers_safety_wit_1 := 
forall (values_size_pre: Z) (values_pre: Z) (PreH1 : (values_size_pre = 0)) ,
  ((( &( "out_data" ) )) # Ptr  |->_)
  **  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_2 := 
forall (values_size_pre: Z) (values_pre: Z) (retval: Z) (PreH1 : (values_size_pre = 0)) ,
  (IntArray.full retval 0 (@nil Z) )
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_3 := 
forall (values_size_pre: Z) (values_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (values_size_pre = 0)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full retval 0 (@nil Z) )
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_4 := 
forall (values_size_pre: Z) (values_pre: Z) (retval: Z) (PreH1 : (0 < values_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (values_size_pre = 0)) ,
  ((( &( "i" ) )) # Int  |-> 0)
  **  (IntArray.full retval 0 (@nil Z) )
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
|--
  “ False ”
.

Definition p022_filter_integers_return_wit_1 := 
forall (values_size_pre: Z) (retval: Z) (PreH1 : (0 >= values_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (values_size_pre = 0)) ,
  TT && emp 
|--
  TT && emp 
.

Definition p022_filter_integers_return_wit_2 := 
forall (values_size_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (values_size_pre = 0)) ,
  TT && emp 
|--
  TT && emp 
.

Definition p022_filter_integers_partial_solve_wit_1_pure := 
forall (values_size_pre: Z) (values_pre: Z) (PreH1 : (values_size_pre = 0)) ,
  ((( &( "out_data" ) )) # Ptr  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
|--
  “ ((values_size_pre * sizeof(INT) ) = 0) ”
.

Definition p022_filter_integers_partial_solve_wit_1_aux := 
forall (values_size_pre: Z) (PreH1 : (values_size_pre = 0)) ,
  TT && emp 
|--
  “ ((values_size_pre * sizeof(INT) ) = 0) ” 
  &&  “ (values_size_pre = 0) ”
  &&  emp
.

Definition p022_filter_integers_partial_solve_wit_1 := p022_filter_integers_partial_solve_wit_1_pure -> p022_filter_integers_partial_solve_wit_1_aux.

Definition p022_filter_integers_partial_solve_wit_2_pure := 
forall (values_size_pre: Z) (values_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (values_size_pre = 0)) ,
  (IntArray.full retval 0 (@nil Z) )
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
|--
  “ (0 = 0) ”
.

Definition p022_filter_integers_partial_solve_wit_2_aux := 
forall (values_size_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (values_size_pre = 0)) ,
  (IntArray.full retval 0 (@nil Z) )
|--
  “ (0 = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (values_size_pre = 0) ”
  &&  (IntArray.full retval 0 (@nil Z) )
.

Definition p022_filter_integers_partial_solve_wit_2 := p022_filter_integers_partial_solve_wit_2_pure -> p022_filter_integers_partial_solve_wit_2_aux.

Definition p022_filter_integers_partial_solve_wit_3_pure := 
forall (values_size_pre: Z) (values_pre: Z) (retval: Z) (PreH1 : (0 >= values_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (values_size_pre = 0)) ,
  (IntArray.full retval 0 (@nil Z) )
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
|--
  “ (0 = 0) ”
.

Definition p022_filter_integers_partial_solve_wit_3_aux := 
forall (values_size_pre: Z) (retval: Z) (PreH1 : (0 >= values_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (values_size_pre = 0)) ,
  (IntArray.full retval 0 (@nil Z) )
|--
  “ (0 = 0) ” 
  &&  “ (0 >= values_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (values_size_pre = 0) ”
  &&  (IntArray.full retval 0 (@nil Z) )
.

Definition p022_filter_integers_partial_solve_wit_3 := p022_filter_integers_partial_solve_wit_3_pure -> p022_filter_integers_partial_solve_wit_3_aux.

(*----- Function make_IntArray -----*)

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p022_filter_integers_safety_wit_1 : p022_filter_integers_safety_wit_1.
Axiom proof_of_p022_filter_integers_safety_wit_2 : p022_filter_integers_safety_wit_2.
Axiom proof_of_p022_filter_integers_safety_wit_3 : p022_filter_integers_safety_wit_3.
Axiom proof_of_p022_filter_integers_safety_wit_4 : p022_filter_integers_safety_wit_4.
Axiom proof_of_p022_filter_integers_return_wit_1 : p022_filter_integers_return_wit_1.
Axiom proof_of_p022_filter_integers_return_wit_2 : p022_filter_integers_return_wit_2.
Axiom proof_of_p022_filter_integers_partial_solve_wit_1_pure : p022_filter_integers_partial_solve_wit_1_pure.
Axiom proof_of_p022_filter_integers_partial_solve_wit_1 : p022_filter_integers_partial_solve_wit_1.
Axiom proof_of_p022_filter_integers_partial_solve_wit_2_pure : p022_filter_integers_partial_solve_wit_2_pure.
Axiom proof_of_p022_filter_integers_partial_solve_wit_2 : p022_filter_integers_partial_solve_wit_2.
Axiom proof_of_p022_filter_integers_partial_solve_wit_3_pure : p022_filter_integers_partial_solve_wit_3_pure.
Axiom proof_of_p022_filter_integers_partial_solve_wit_3 : p022_filter_integers_partial_solve_wit_3.

End VC_Correct.
