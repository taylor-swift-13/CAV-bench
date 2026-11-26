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
Require Import p102_choose_num.
Local Open Scope sac.

(*----- Function p102_choose_num -----*)

Definition p102_choose_num_safety_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre < x_pre)) (PreH2 : (problem_102_pre x_pre y_pre )) (PreH3 : (1 <= x_pre)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : (1 <= y_pre)) (PreH6 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p102_choose_num_safety_wit_2 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre < x_pre)) (PreH2 : (problem_102_pre x_pre y_pre )) (PreH3 : (1 <= x_pre)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : (1 <= y_pre)) (PreH6 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_3 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre = x_pre)) (PreH2 : (y_pre >= x_pre)) (PreH3 : (problem_102_pre x_pre y_pre )) (PreH4 : (1 <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (1 <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((y_pre <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p102_choose_num_safety_wit_4 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre = x_pre)) (PreH2 : (y_pre >= x_pre)) (PreH3 : (problem_102_pre x_pre y_pre )) (PreH4 : (1 <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (1 <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p102_choose_num_safety_wit_5 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre = x_pre)) (PreH2 : (y_pre >= x_pre)) (PreH3 : (problem_102_pre x_pre y_pre )) (PreH4 : (1 <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (1 <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_6 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre = x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p102_choose_num_safety_wit_7 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre = x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_8 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : (y_pre = x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((y_pre <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p102_choose_num_safety_wit_9 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre <> x_pre)) (PreH2 : (y_pre >= x_pre)) (PreH3 : (problem_102_pre x_pre y_pre )) (PreH4 : (1 <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (1 <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((y_pre <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p102_choose_num_safety_wit_10 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre <> x_pre)) (PreH2 : (y_pre >= x_pre)) (PreH3 : (problem_102_pre x_pre y_pre )) (PreH4 : (1 <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (1 <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p102_choose_num_safety_wit_11 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : (y_pre = x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p102_choose_num_safety_wit_12 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre <> x_pre)) (PreH2 : (y_pre >= x_pre)) (PreH3 : (problem_102_pre x_pre y_pre )) (PreH4 : (1 <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (1 <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_13 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : (y_pre = x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_14 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : ((y_pre % ( 2 ) ) <> 1)) (PreH3 : (y_pre = x_pre)) (PreH4 : (y_pre >= x_pre)) (PreH5 : (problem_102_pre x_pre y_pre )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= y_pre)) (PreH9 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ False ”
.

Definition p102_choose_num_safety_wit_15 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre <> x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((y_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y_pre - 1 )) ”
.

Definition p102_choose_num_safety_wit_16 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre <> x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_return_wit_1 := 
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : (y_pre <> x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec x_pre y_pre y_pre ) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : (y_pre <> x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec x_pre y_pre y_pre ) ”
  &&  emp
).

Definition p102_choose_num_return_wit_1_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : (y_pre <> x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  (problem_102_spec x_pre y_pre y_pre )
.

Definition p102_choose_num_return_wit_2 := 
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : ((y_pre % ( 2 ) ) <> 1)) (PreH3 : (y_pre = x_pre)) (PreH4 : (y_pre >= x_pre)) (PreH5 : (problem_102_pre x_pre y_pre )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= y_pre)) (PreH9 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec x_pre y_pre y_pre ) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : ((y_pre % ( 2 ) ) <> 1)) (PreH3 : (y_pre = x_pre)) (PreH4 : (y_pre >= x_pre)) (PreH5 : (problem_102_pre x_pre y_pre )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= y_pre)) (PreH9 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec y_pre y_pre y_pre ) ”
  &&  emp
).

Definition p102_choose_num_return_wit_2_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) <> 1)) (PreH2 : ((y_pre % ( 2 ) ) <> 1)) (PreH3 : (y_pre = x_pre)) (PreH4 : (y_pre >= x_pre)) (PreH5 : (problem_102_pre x_pre y_pre )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= y_pre)) (PreH9 : (y_pre <= INT_MAX)) ,
  (problem_102_spec y_pre y_pre y_pre )
.

Definition p102_choose_num_return_wit_3 := 
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre <> x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec x_pre y_pre (y_pre - 1 ) ) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre <> x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec x_pre y_pre (y_pre - 1 ) ) ”
  &&  emp
).

Definition p102_choose_num_return_wit_3_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre <> x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  (problem_102_spec x_pre y_pre (y_pre - 1 ) )
.

Definition p102_choose_num_return_wit_4 := 
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre = x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec x_pre y_pre (-1) ) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre = x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec y_pre y_pre (-1) ) ”
  &&  emp
).

Definition p102_choose_num_return_wit_4_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : ((y_pre % ( 2 ) ) = 1)) (PreH2 : (y_pre = x_pre)) (PreH3 : (y_pre >= x_pre)) (PreH4 : (problem_102_pre x_pre y_pre )) (PreH5 : (1 <= x_pre)) (PreH6 : (x_pre <= INT_MAX)) (PreH7 : (1 <= y_pre)) (PreH8 : (y_pre <= INT_MAX)) ,
  (problem_102_spec y_pre y_pre (-1) )
.

Definition p102_choose_num_return_wit_5 := 
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre < x_pre)) (PreH2 : (problem_102_pre x_pre y_pre )) (PreH3 : (1 <= x_pre)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : (1 <= y_pre)) (PreH6 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec x_pre y_pre (-1) ) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre < x_pre)) (PreH2 : (problem_102_pre x_pre y_pre )) (PreH3 : (1 <= x_pre)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : (1 <= y_pre)) (PreH6 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (problem_102_spec x_pre y_pre (-1) ) ”
  &&  emp
).

Definition p102_choose_num_return_wit_5_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (y_pre < x_pre)) (PreH2 : (problem_102_pre x_pre y_pre )) (PreH3 : (1 <= x_pre)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : (1 <= y_pre)) (PreH6 : (y_pre <= INT_MAX)) ,
  (problem_102_spec x_pre y_pre (-1) )
.

Module Type VC_Correct.


Axiom proof_of_p102_choose_num_safety_wit_1 : p102_choose_num_safety_wit_1.
Axiom proof_of_p102_choose_num_safety_wit_2 : p102_choose_num_safety_wit_2.
Axiom proof_of_p102_choose_num_safety_wit_3 : p102_choose_num_safety_wit_3.
Axiom proof_of_p102_choose_num_safety_wit_4 : p102_choose_num_safety_wit_4.
Axiom proof_of_p102_choose_num_safety_wit_5 : p102_choose_num_safety_wit_5.
Axiom proof_of_p102_choose_num_safety_wit_6 : p102_choose_num_safety_wit_6.
Axiom proof_of_p102_choose_num_safety_wit_7 : p102_choose_num_safety_wit_7.
Axiom proof_of_p102_choose_num_safety_wit_8 : p102_choose_num_safety_wit_8.
Axiom proof_of_p102_choose_num_safety_wit_9 : p102_choose_num_safety_wit_9.
Axiom proof_of_p102_choose_num_safety_wit_10 : p102_choose_num_safety_wit_10.
Axiom proof_of_p102_choose_num_safety_wit_11 : p102_choose_num_safety_wit_11.
Axiom proof_of_p102_choose_num_safety_wit_12 : p102_choose_num_safety_wit_12.
Axiom proof_of_p102_choose_num_safety_wit_13 : p102_choose_num_safety_wit_13.
Axiom proof_of_p102_choose_num_safety_wit_14 : p102_choose_num_safety_wit_14.
Axiom proof_of_p102_choose_num_safety_wit_15 : p102_choose_num_safety_wit_15.
Axiom proof_of_p102_choose_num_safety_wit_16 : p102_choose_num_safety_wit_16.
Axiom proof_of_p102_choose_num_return_wit_1 : p102_choose_num_return_wit_1.
Axiom proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Axiom proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Axiom proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Axiom proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.

End VC_Correct.
