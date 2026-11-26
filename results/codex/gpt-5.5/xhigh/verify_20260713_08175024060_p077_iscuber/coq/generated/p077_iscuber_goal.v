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

(*----- Function p077_iscuber -----*)

Definition p077_iscuber_safety_wit_1 := 
forall (a_pre: Z) (PreH1 : (INT_MIN < a_pre)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= (Zabs (a_pre)))) (PreH5 : ((Zabs (a_pre)) <= 2146689000)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_2 := 
forall (a_pre: Z) (i: Z) (PreH1 : (INT_MIN < a_pre)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= (Zabs (a_pre)))) (PreH5 : ((Zabs (a_pre)) <= 2146689000)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_3 := 
forall (a_pre: Z) (i: Z) (PreH1 : (INT_MIN < a_pre)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= (Zabs (a_pre)))) (PreH5 : ((Zabs (a_pre)) <= 2146689000)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_4 := 
forall (a_pre: Z) (i: Z) (retval: Z) (PreH1 : (((i * i ) * i ) <= retval)) (PreH2 : (retval = (Zabs (a_pre)))) (PreH3 : (INT_MIN < a_pre)) (PreH4 : ((-2146689000) <= a_pre)) (PreH5 : (a_pre <= 2146689000)) (PreH6 : (0 <= (Zabs (a_pre)))) (PreH7 : ((Zabs (a_pre)) <= 2146689000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 1290)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_5 := 
forall (a_pre: Z) (i: Z) (retval: Z) (PreH1 : (((i * i ) * i ) <= retval)) (PreH2 : (retval = (Zabs (a_pre)))) (PreH3 : (INT_MIN < a_pre)) (PreH4 : ((-2146689000) <= a_pre)) (PreH5 : (a_pre <= 2146689000)) (PreH6 : (0 <= (Zabs (a_pre)))) (PreH7 : ((Zabs (a_pre)) <= 2146689000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 1290)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_6 := 
forall (a_pre: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (((i * i ) * i ) = retval_2)) (PreH2 : (retval_2 = (Zabs (a_pre)))) (PreH3 : (((i * i ) * i ) <= retval)) (PreH4 : (retval = (Zabs (a_pre)))) (PreH5 : (INT_MIN < a_pre)) (PreH6 : ((-2146689000) <= a_pre)) (PreH7 : (a_pre <= 2146689000)) (PreH8 : (0 <= (Zabs (a_pre)))) (PreH9 : ((Zabs (a_pre)) <= 2146689000)) (PreH10 : (0 <= i)) (PreH11 : (i <= 1290)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_7 := 
forall (a_pre: Z) (i: Z) (retval: Z) (PreH1 : (((i * i ) * i ) > retval)) (PreH2 : (retval = (Zabs (a_pre)))) (PreH3 : (INT_MIN < a_pre)) (PreH4 : ((-2146689000) <= a_pre)) (PreH5 : (a_pre <= 2146689000)) (PreH6 : (0 <= (Zabs (a_pre)))) (PreH7 : ((Zabs (a_pre)) <= 2146689000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 1290)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_8 := 
forall (a_pre: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (((i * i ) * i ) <> retval_2)) (PreH2 : (retval_2 = (Zabs (a_pre)))) (PreH3 : (((i * i ) * i ) <= retval)) (PreH4 : (retval = (Zabs (a_pre)))) (PreH5 : (INT_MIN < a_pre)) (PreH6 : ((-2146689000) <= a_pre)) (PreH7 : (a_pre <= 2146689000)) (PreH8 : (0 <= (Zabs (a_pre)))) (PreH9 : ((Zabs (a_pre)) <= 2146689000)) (PreH10 : (0 <= i)) (PreH11 : (i <= 1290)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p077_iscuber_entail_wit_1 := 
forall (a_pre: Z) (PreH1 : (INT_MIN < a_pre)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= (Zabs (a_pre)))) (PreH5 : ((Zabs (a_pre)) <= 2146689000)) ,
  TT && emp 
|--
  “ (INT_MIN < a_pre) ” 
  &&  “ ((-2146689000) <= a_pre) ” 
  &&  “ (a_pre <= 2146689000) ” 
  &&  “ (0 <= (Zabs (a_pre))) ” 
  &&  “ ((Zabs (a_pre)) <= 2146689000) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1290) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> (((k * k ) * k ) <> (Zabs (a_pre)))) ”
  &&  emp
.

Definition p077_iscuber_entail_wit_2 := 
(
forall (a_pre: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (((i * i ) * i ) <> retval_2)) (PreH2 : (retval_2 = (Zabs (a_pre)))) (PreH3 : (((i * i ) * i ) <= retval)) (PreH4 : (retval = (Zabs (a_pre)))) (PreH5 : (INT_MIN < a_pre)) (PreH6 : ((-2146689000) <= a_pre)) (PreH7 : (a_pre <= 2146689000)) (PreH8 : (0 <= (Zabs (a_pre)))) (PreH9 : ((Zabs (a_pre)) <= 2146689000)) (PreH10 : (0 <= i)) (PreH11 : (i <= 1290)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  TT && emp 
|--
  “ (INT_MIN < a_pre) ” 
  &&  “ ((-2146689000) <= a_pre) ” 
  &&  “ (a_pre <= 2146689000) ” 
  &&  “ (0 <= (Zabs (a_pre))) ” 
  &&  “ ((Zabs (a_pre)) <= 2146689000) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 1290) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (((k * k ) * k ) <> (Zabs (a_pre)))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (((i * i ) * i ) <> retval_2)) (PreH2 : (retval_2 = (Zabs (a_pre)))) (PreH3 : (((i * i ) * i ) <= retval)) (PreH4 : (retval = (Zabs (a_pre)))) (PreH5 : (INT_MIN < a_pre)) (PreH6 : ((-2146689000) <= a_pre)) (PreH7 : (a_pre <= 2146689000)) (PreH8 : (0 <= (Zabs (a_pre)))) (PreH9 : ((Zabs (a_pre)) <= 2146689000)) (PreH10 : (0 <= i)) (PreH11 : (i <= 1290)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  TT && emp 
|--
  “ ((((0 * 0 ) * 0 ) <> (Zabs (a_pre))) /\ (((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) ) <> (Zabs (a_pre)))) ” 
  &&  “ ((i + 1 ) <= 1290) ”
  &&  emp
).

Definition p077_iscuber_entail_wit_2_split_goal_1 := 
forall (a_pre: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (((i * i ) * i ) <> retval_2)) (PreH2 : (retval_2 = (Zabs (a_pre)))) (PreH3 : (((i * i ) * i ) <= retval)) (PreH4 : (retval = (Zabs (a_pre)))) (PreH5 : (INT_MIN < a_pre)) (PreH6 : ((-2146689000) <= a_pre)) (PreH7 : (a_pre <= 2146689000)) (PreH8 : (0 <= (Zabs (a_pre)))) (PreH9 : ((Zabs (a_pre)) <= 2146689000)) (PreH10 : (0 <= i)) (PreH11 : (i <= 1290)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((((0 * 0 ) * 0 ) <> (Zabs (a_pre))) /\ (((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) ) <> (Zabs (a_pre))))
.

Definition p077_iscuber_entail_wit_2_split_goal_2 := 
forall (a_pre: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (((i * i ) * i ) <> retval_2)) (PreH2 : (retval_2 = (Zabs (a_pre)))) (PreH3 : (((i * i ) * i ) <= retval)) (PreH4 : (retval = (Zabs (a_pre)))) (PreH5 : (INT_MIN < a_pre)) (PreH6 : ((-2146689000) <= a_pre)) (PreH7 : (a_pre <= 2146689000)) (PreH8 : (0 <= (Zabs (a_pre)))) (PreH9 : ((Zabs (a_pre)) <= 2146689000)) (PreH10 : (0 <= i)) (PreH11 : (i <= 1290)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((i + 1 ) <= 1290)
.

Definition p077_iscuber_return_wit_1 := 
forall (a_pre: Z) (i: Z) (retval: Z) (PreH1 : (((i * i ) * i ) > retval)) (PreH2 : (retval = (Zabs (a_pre)))) (PreH3 : (INT_MIN < a_pre)) (PreH4 : ((-2146689000) <= a_pre)) (PreH5 : (a_pre <= 2146689000)) (PreH6 : (0 <= (Zabs (a_pre)))) (PreH7 : ((Zabs (a_pre)) <= 2146689000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 1290)) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (((k_3 * k_3 ) * k_3 ) <> (Zabs (a_pre))))) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , ((0 <= k) -> (((k * k ) * k ) <> (Zabs (a_pre)))) ”
  &&  emp
.

Definition p077_iscuber_return_wit_2 := 
(
forall (a_pre: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (((i * i ) * i ) = retval_2)) (PreH2 : (retval_2 = (Zabs (a_pre)))) (PreH3 : (((i * i ) * i ) <= retval)) (PreH4 : (retval = (Zabs (a_pre)))) (PreH5 : (INT_MIN < a_pre)) (PreH6 : ((-2146689000) <= a_pre)) (PreH7 : (a_pre <= 2146689000)) (PreH8 : (0 <= (Zabs (a_pre)))) (PreH9 : ((Zabs (a_pre)) <= 2146689000)) (PreH10 : (0 <= i)) (PreH11 : (i <= 1290)) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (((k_3 * k_3 ) * k_3 ) <> (Zabs (a_pre))))) ,
  TT && emp 
|--
  EX (k_2: Z) ,
  “ (1 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (((k_2 * k_2 ) * k_2 ) = (Zabs (a_pre))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (((i * i ) * i ) = retval_2)) (PreH2 : (retval_2 = (Zabs (a_pre)))) (PreH3 : (((i * i ) * i ) <= retval)) (PreH4 : (retval = (Zabs (a_pre)))) (PreH5 : (INT_MIN < a_pre)) (PreH6 : ((-2146689000) <= a_pre)) (PreH7 : (a_pre <= 2146689000)) (PreH8 : (0 <= (Zabs (a_pre)))) (PreH9 : ((Zabs (a_pre)) <= 2146689000)) (PreH10 : (0 <= i)) (PreH11 : (i <= 1290)) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (((k_3 * k_3 ) * k_3 ) <> (Zabs (a_pre))))) ,
  TT && emp 
|--
  EX (k_2: Z) ,
  “ (0 <= k_2) ” 
  &&  “ (((k_2 * k_2 ) * k_2 ) = (Zabs (a_pre))) ”
  &&  emp
).

Definition p077_iscuber_partial_solve_wit_1_pure := 
forall (a_pre: Z) (i: Z) (PreH1 : (INT_MIN < a_pre)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= (Zabs (a_pre)))) (PreH5 : ((Zabs (a_pre)) <= 2146689000)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ”
.

Definition p077_iscuber_partial_solve_wit_1_aux := 
forall (a_pre: Z) (i: Z) (PreH1 : (INT_MIN < a_pre)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= (Zabs (a_pre)))) (PreH5 : ((Zabs (a_pre)) <= 2146689000)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  TT && emp 
|--
  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ ((-2146689000) <= a_pre) ” 
  &&  “ (a_pre <= 2146689000) ” 
  &&  “ (0 <= (Zabs (a_pre))) ” 
  &&  “ ((Zabs (a_pre)) <= 2146689000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 1290) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre)))) ”
  &&  emp
.

Definition p077_iscuber_partial_solve_wit_1 := p077_iscuber_partial_solve_wit_1_pure -> p077_iscuber_partial_solve_wit_1_aux.

Definition p077_iscuber_partial_solve_wit_2_pure := 
forall (a_pre: Z) (i: Z) (retval: Z) (PreH1 : (((i * i ) * i ) <= retval)) (PreH2 : (retval = (Zabs (a_pre)))) (PreH3 : (INT_MIN < a_pre)) (PreH4 : ((-2146689000) <= a_pre)) (PreH5 : (a_pre <= 2146689000)) (PreH6 : (0 <= (Zabs (a_pre)))) (PreH7 : ((Zabs (a_pre)) <= 2146689000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 1290)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ”
.

Definition p077_iscuber_partial_solve_wit_2_aux := 
forall (a_pre: Z) (i: Z) (retval: Z) (PreH1 : (((i * i ) * i ) <= retval)) (PreH2 : (retval = (Zabs (a_pre)))) (PreH3 : (INT_MIN < a_pre)) (PreH4 : ((-2146689000) <= a_pre)) (PreH5 : (a_pre <= 2146689000)) (PreH6 : (0 <= (Zabs (a_pre)))) (PreH7 : ((Zabs (a_pre)) <= 2146689000)) (PreH8 : (0 <= i)) (PreH9 : (i <= 1290)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre))))) ,
  TT && emp 
|--
  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (((i * i ) * i ) <= retval) ” 
  &&  “ (retval = (Zabs (a_pre))) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ ((-2146689000) <= a_pre) ” 
  &&  “ (a_pre <= 2146689000) ” 
  &&  “ (0 <= (Zabs (a_pre))) ” 
  &&  “ ((Zabs (a_pre)) <= 2146689000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 1290) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> (Zabs (a_pre)))) ”
  &&  emp
.

Definition p077_iscuber_partial_solve_wit_2 := p077_iscuber_partial_solve_wit_2_pure -> p077_iscuber_partial_solve_wit_2_aux.

Module Type VC_Correct.


Axiom proof_of_p077_iscuber_safety_wit_1 : p077_iscuber_safety_wit_1.
Axiom proof_of_p077_iscuber_safety_wit_2 : p077_iscuber_safety_wit_2.
Axiom proof_of_p077_iscuber_safety_wit_3 : p077_iscuber_safety_wit_3.
Axiom proof_of_p077_iscuber_safety_wit_4 : p077_iscuber_safety_wit_4.
Axiom proof_of_p077_iscuber_safety_wit_5 : p077_iscuber_safety_wit_5.
Axiom proof_of_p077_iscuber_safety_wit_6 : p077_iscuber_safety_wit_6.
Axiom proof_of_p077_iscuber_safety_wit_7 : p077_iscuber_safety_wit_7.
Axiom proof_of_p077_iscuber_safety_wit_8 : p077_iscuber_safety_wit_8.
Axiom proof_of_p077_iscuber_entail_wit_1 : p077_iscuber_entail_wit_1.
Axiom proof_of_p077_iscuber_entail_wit_2 : p077_iscuber_entail_wit_2.
Axiom proof_of_p077_iscuber_return_wit_1 : p077_iscuber_return_wit_1.
Axiom proof_of_p077_iscuber_return_wit_2 : p077_iscuber_return_wit_2.
Axiom proof_of_p077_iscuber_partial_solve_wit_1_pure : p077_iscuber_partial_solve_wit_1_pure.
Axiom proof_of_p077_iscuber_partial_solve_wit_1 : p077_iscuber_partial_solve_wit_1.
Axiom proof_of_p077_iscuber_partial_solve_wit_2_pure : p077_iscuber_partial_solve_wit_2_pure.
Axiom proof_of_p077_iscuber_partial_solve_wit_2 : p077_iscuber_partial_solve_wit_2.

End VC_Correct.
