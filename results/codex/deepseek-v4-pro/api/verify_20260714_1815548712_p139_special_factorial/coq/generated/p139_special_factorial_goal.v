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
Require Import p139_special_factorial.
Local Open Scope sac.

(*----- Function p139_special_factorial -----*)

Definition p139_special_factorial_safety_wit_1 := 
forall (n_pre: Z) ,
  “ (problem_139_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 8) ”
  &&  ((( &( "bfact" ) )) # Int64  |->_)
  **  ((( &( "fact" ) )) # Int64  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p139_special_factorial_safety_wit_2 := 
forall (n_pre: Z) ,
  “ (problem_139_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 8) ”
  &&  ((( &( "fact" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p139_special_factorial_safety_wit_3 := 
forall (n_pre: Z) ,
  “ (problem_139_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 8) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "bfact" ) )) # Int64  |-> 1)
  **  ((( &( "fact" ) )) # Int64  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p139_special_factorial_safety_wit_4 := 
forall (n_pre: Z) (bi: Z) (fi: Z) (i: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (n_pre <= 8) ” 
  &&  “ (fi = (factorial ((i - 1 )))) ” 
  &&  “ (bi = (bfact_coq ((i - 1 )))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fact" ) )) # Int64  |-> fi)
  **  ((( &( "bfact" ) )) # Int64  |-> bi)
|--
  “ ((fi * i ) <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= (fi * i )) ”
.

Definition p139_special_factorial_safety_wit_5 := 
forall (n_pre: Z) (bi: Z) (fi: Z) (i: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (n_pre <= 8) ” 
  &&  “ (fi = (factorial ((i - 1 )))) ” 
  &&  “ (bi = (bfact_coq ((i - 1 )))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fact" ) )) # Int64  |-> (fi * i ))
  **  ((( &( "bfact" ) )) # Int64  |-> bi)
|--
  “ ((bi * (fi * i ) ) <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= (bi * (fi * i ) )) ”
.

Definition p139_special_factorial_safety_wit_6 := 
forall (n_pre: Z) (bi: Z) (fi: Z) (i: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (n_pre <= 8) ” 
  &&  “ (fi = (factorial ((i - 1 )))) ” 
  &&  “ (bi = (bfact_coq ((i - 1 )))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fact" ) )) # Int64  |-> (fi * i ))
  **  ((( &( "bfact" ) )) # Int64  |-> (bi * (fi * i ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p139_special_factorial_entail_wit_1 := 
forall (n_pre: Z) ,
  “ (problem_139_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 8) ”
  &&  emp
|--
  “ (1 <= 1) ” 
  &&  “ (1 <= (n_pre + 1 )) ” 
  &&  “ (n_pre <= 8) ” 
  &&  “ (1 = (factorial ((1 - 1 )))) ” 
  &&  “ (1 = (bfact_coq ((1 - 1 )))) ”
  &&  emp
.

Definition p139_special_factorial_entail_wit_2 := 
forall (n_pre: Z) (bi: Z) (fi: Z) (i: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (n_pre <= 8) ” 
  &&  “ (fi = (factorial ((i - 1 )))) ” 
  &&  “ (bi = (bfact_coq ((i - 1 )))) ”
  &&  emp
|--
  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (n_pre <= 8) ” 
  &&  “ ((fi * i ) = (factorial (((i + 1 ) - 1 )))) ” 
  &&  “ ((bi * (fi * i ) ) = (bfact_coq (((i + 1 ) - 1 )))) ”
  &&  emp
.

Definition p139_special_factorial_return_wit_1 := 
forall (n_pre: Z) (bi: Z) (fi: Z) (i: Z) ,
  “ (i > n_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (n_pre <= 8) ” 
  &&  “ (fi = (factorial ((i - 1 )))) ” 
  &&  “ (bi = (bfact_coq ((i - 1 )))) ”
  &&  emp
|--
  “ (problem_139_spec n_pre bi ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_p139_special_factorial_safety_wit_1 : p139_special_factorial_safety_wit_1.
Axiom proof_of_p139_special_factorial_safety_wit_2 : p139_special_factorial_safety_wit_2.
Axiom proof_of_p139_special_factorial_safety_wit_3 : p139_special_factorial_safety_wit_3.
Axiom proof_of_p139_special_factorial_safety_wit_4 : p139_special_factorial_safety_wit_4.
Axiom proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Axiom proof_of_p139_special_factorial_safety_wit_6 : p139_special_factorial_safety_wit_6.
Axiom proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Axiom proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Axiom proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.

End VC_Correct.
