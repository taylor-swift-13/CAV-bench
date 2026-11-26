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
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p077_iscuber -----*)

Definition p077_iscuber_safety_wit_1 := 
forall (a_pre: Z) (PreH1 : (a_pre < 0)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) ,
  ((( &( "abs_a" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (a_pre <> (INT_MIN)) ”
.

Definition p077_iscuber_safety_wit_2 := 
forall (a_pre: Z) (PreH1 : ((-2146689000) <= a_pre)) (PreH2 : (a_pre <= 2146689000)) ,
  ((( &( "abs_a" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_3 := 
forall (a_pre: Z) (PreH1 : (a_pre < 0)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "abs_a" ) )) # Int  |-> (-a_pre))
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_4 := 
forall (a_pre: Z) (PreH1 : (a_pre >= 0)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "abs_a" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_5 := 
forall (a_pre: Z) (i: Z) (abs_a: Z) (PreH1 : (0 <= abs_a)) (PreH2 : (abs_a <= 2146689000)) (PreH3 : (a_pre < 0)) (PreH4 : (abs_a = (-a_pre))) (PreH5 : (0 <= i)) (PreH6 : (i <= 1290)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> abs_a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_6 := 
forall (a_pre: Z) (i: Z) (PreH1 : (0 <= a_pre)) (PreH2 : (a_pre <= 2146689000)) (PreH3 : (0 <= a_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1290)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_7 := 
forall (a_pre: Z) (i: Z) (abs_a: Z) (PreH1 : (0 <= abs_a)) (PreH2 : (abs_a <= 2146689000)) (PreH3 : (a_pre < 0)) (PreH4 : (abs_a = (-a_pre))) (PreH5 : (0 <= i)) (PreH6 : (i <= 1290)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> abs_a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_8 := 
forall (a_pre: Z) (i: Z) (PreH1 : (0 <= a_pre)) (PreH2 : (a_pre <= 2146689000)) (PreH3 : (0 <= a_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1290)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_9 := 
forall (a_pre: Z) (i: Z) (abs_a: Z) (PreH1 : (((i * i ) * i ) <= abs_a)) (PreH2 : (0 <= abs_a)) (PreH3 : (abs_a <= 2146689000)) (PreH4 : (a_pre < 0)) (PreH5 : (abs_a = (-a_pre))) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> abs_a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_10 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <= a_pre)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= a_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1290)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_11 := 
forall (a_pre: Z) (i: Z) (abs_a: Z) (PreH1 : (((i * i ) * i ) <= abs_a)) (PreH2 : (0 <= abs_a)) (PreH3 : (abs_a <= 2146689000)) (PreH4 : (a_pre < 0)) (PreH5 : (abs_a = (-a_pre))) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> abs_a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_12 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <= a_pre)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= a_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1290)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_13 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) = a_pre)) (PreH2 : (((i * i ) * i ) <= a_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= 2146689000)) (PreH5 : (0 <= a_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_14 := 
forall (a_pre: Z) (i: Z) (abs_a: Z) (PreH1 : (((i * i ) * i ) = abs_a)) (PreH2 : (((i * i ) * i ) <= abs_a)) (PreH3 : (0 <= abs_a)) (PreH4 : (abs_a <= 2146689000)) (PreH5 : (a_pre < 0)) (PreH6 : (abs_a = (-a_pre))) (PreH7 : (0 <= i)) (PreH8 : (i <= 1290)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> abs_a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_15 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <> a_pre)) (PreH2 : (((i * i ) * i ) <= a_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= 2146689000)) (PreH5 : (0 <= a_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p077_iscuber_safety_wit_16 := 
forall (a_pre: Z) (i: Z) (abs_a: Z) (PreH1 : (((i * i ) * i ) <> abs_a)) (PreH2 : (((i * i ) * i ) <= abs_a)) (PreH3 : (0 <= abs_a)) (PreH4 : (abs_a <= 2146689000)) (PreH5 : (a_pre < 0)) (PreH6 : (abs_a = (-a_pre))) (PreH7 : (0 <= i)) (PreH8 : (i <= 1290)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> abs_a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p077_iscuber_safety_wit_17 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) > a_pre)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= a_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1290)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_18 := 
forall (a_pre: Z) (i: Z) (abs_a: Z) (PreH1 : (((i * i ) * i ) > abs_a)) (PreH2 : (0 <= abs_a)) (PreH3 : (abs_a <= 2146689000)) (PreH4 : (a_pre < 0)) (PreH5 : (abs_a = (-a_pre))) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "abs_a" ) )) # Int  |-> abs_a)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_entail_wit_1_1 := 
forall (a_pre: Z) (PreH1 : (a_pre < 0)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) ,
  ((( &( "abs_a" ) )) # Int  |-> (-a_pre))
|--
  EX (abs_a: Z) ,
  “ (0 <= abs_a) ” 
  &&  “ (abs_a <= 2146689000) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (abs_a = (-a_pre)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1290) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> (((k * k ) * k ) <> abs_a)) ”
  &&  ((( &( "abs_a" ) )) # Int  |-> abs_a)
.

Definition p077_iscuber_entail_wit_1_2 := 
forall (a_pre: Z) (PreH1 : (a_pre >= 0)) (PreH2 : ((-2146689000) <= a_pre)) (PreH3 : (a_pre <= 2146689000)) ,
  TT && emp 
|--
  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= 2146689000) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1290) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> (((k * k ) * k ) <> a_pre)) ”
  &&  emp
.

Definition p077_iscuber_entail_wit_2_1 := 
(
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <> a_pre)) (PreH2 : (((i * i ) * i ) <= a_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= 2146689000)) (PreH5 : (0 <= a_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  TT && emp 
|--
  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= 2146689000) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 1290) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (((k * k ) * k ) <> a_pre)) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <> a_pre)) (PreH2 : (((i * i ) * i ) <= a_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= 2146689000)) (PreH5 : (0 <= a_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  TT && emp 
|--
  “ ((((0 * 0 ) * 0 ) <> a_pre) /\ (((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) ) <> a_pre)) ”
  &&  emp
).

Definition p077_iscuber_entail_wit_2_1_split_goal_1 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <> a_pre)) (PreH2 : (((i * i ) * i ) <= a_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= 2146689000)) (PreH5 : (0 <= a_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> a_pre))) ,
  ((((0 * 0 ) * 0 ) <> a_pre) /\ (((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) ) <> a_pre))
.

Definition p077_iscuber_entail_wit_2_2 := 
(
forall (a_pre: Z) (i: Z) (abs_a_2: Z) (PreH1 : (((i * i ) * i ) <> abs_a_2)) (PreH2 : (((i * i ) * i ) <= abs_a_2)) (PreH3 : (0 <= abs_a_2)) (PreH4 : (abs_a_2 <= 2146689000)) (PreH5 : (a_pre < 0)) (PreH6 : (abs_a_2 = (-a_pre))) (PreH7 : (0 <= i)) (PreH8 : (i <= 1290)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a_2))) ,
  ((( &( "abs_a" ) )) # Int  |-> abs_a_2)
|--
  EX (abs_a: Z) ,
  “ (0 <= abs_a) ” 
  &&  “ (abs_a <= 2146689000) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (abs_a = (-a_pre)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 1290) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (((k * k ) * k ) <> abs_a)) ”
  &&  ((( &( "abs_a" ) )) # Int  |-> abs_a)
) \/
(
forall (a_pre: Z) (i: Z) (abs_a_2: Z) (PreH1 : (((i * i ) * i ) <> abs_a_2)) (PreH2 : (((i * i ) * i ) <= abs_a_2)) (PreH3 : (0 <= abs_a_2)) (PreH4 : (abs_a_2 <= 2146689000)) (PreH5 : (a_pre < 0)) (PreH6 : (abs_a_2 = (-a_pre))) (PreH7 : (0 <= i)) (PreH8 : (i <= 1290)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a_2))) ,
  TT && emp 
|--
  “ ((((0 * 0 ) * 0 ) <> (-a_pre)) /\ (((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) ) <> (-a_pre))) ”
  &&  emp
).

Definition p077_iscuber_entail_wit_2_2_split_goal_1 := 
forall (a_pre: Z) (i: Z) (abs_a_2: Z) (PreH1 : (((i * i ) * i ) <> abs_a_2)) (PreH2 : (((i * i ) * i ) <= abs_a_2)) (PreH3 : (0 <= abs_a_2)) (PreH4 : (abs_a_2 <= 2146689000)) (PreH5 : (a_pre < 0)) (PreH6 : (abs_a_2 = (-a_pre))) (PreH7 : (0 <= i)) (PreH8 : (i <= 1290)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (((k * k ) * k ) <> abs_a_2))) ,
  ((((0 * 0 ) * 0 ) <> (-a_pre)) /\ (((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) ) <> (-a_pre)))
.

Definition p077_iscuber_return_wit_1 := 
(
forall (a_pre: Z) (i: Z) (i_2: Z) (i_5: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) > a_pre)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= a_pre)) (PreH5 : (0 <= i_5)) (PreH6 : (i_5 <= 1290)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> a_pre))) ,
  TT && emp 
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ ((0 = 1) -> (((0 <= a_pre) /\ exists (i: Z) , ((0 <= i) /\ (((i * i ) * i ) = a_pre))) \/ ((a_pre < 0) /\ exists (i_2: Z) , ((0 <= i_2) /\ (((i_2 * i_2 ) * i_2 ) = (-a_pre)))))) ” 
  &&  “ ((0 = 0) -> (((0 <= a_pre) /\ forall (i_3: Z) , ((0 <= i_3) -> (((i_3 * i_3 ) * i_3 ) <> a_pre))) \/ ((a_pre < 0) /\ forall (i_4: Z) , ((0 <= i_4) -> (((i_4 * i_4 ) * i_4 ) <> (-a_pre)))))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i_5: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) > a_pre)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= a_pre)) (PreH5 : (0 <= i_5)) (PreH6 : (i_5 <= 1290)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> a_pre))) ,
  TT && emp 
|--
  “ ((0 = 0) -> (((0 <= a_pre) /\ forall (i_3: Z) , ((0 <= i_3) -> (((i_3 * i_3 ) * i_3 ) <> a_pre))) \/ ((a_pre < 0) /\ forall (i_4: Z) , ((0 <= i_4) -> (((i_4 * i_4 ) * i_4 ) <> (-a_pre)))))) ”
  &&  emp
).

Definition p077_iscuber_return_wit_1_split_goal_1 := 
forall (a_pre: Z) (i_5: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) > a_pre)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2146689000)) (PreH4 : (0 <= a_pre)) (PreH5 : (0 <= i_5)) (PreH6 : (i_5 <= 1290)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> a_pre))) ,
  ((0 = 0) -> (((0 <= a_pre) /\ forall (i_3: Z) , ((0 <= i_3) -> (((i_3 * i_3 ) * i_3 ) <> a_pre))) \/ ((a_pre < 0) /\ forall (i_4: Z) , ((0 <= i_4) -> (((i_4 * i_4 ) * i_4 ) <> (-a_pre))))))
.

Definition p077_iscuber_return_wit_2 := 
(
forall (a_pre: Z) (i: Z) (i_2: Z) (i_5: Z) (abs_a: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) > abs_a)) (PreH2 : (0 <= abs_a)) (PreH3 : (abs_a <= 2146689000)) (PreH4 : (a_pre < 0)) (PreH5 : (abs_a = (-a_pre))) (PreH6 : (0 <= i_5)) (PreH7 : (i_5 <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> abs_a))) ,
  TT && emp 
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ ((0 = 1) -> (((0 <= a_pre) /\ exists (i: Z) , ((0 <= i) /\ (((i * i ) * i ) = a_pre))) \/ ((a_pre < 0) /\ exists (i_2: Z) , ((0 <= i_2) /\ (((i_2 * i_2 ) * i_2 ) = (-a_pre)))))) ” 
  &&  “ ((0 = 0) -> (((0 <= a_pre) /\ forall (i_3: Z) , ((0 <= i_3) -> (((i_3 * i_3 ) * i_3 ) <> a_pre))) \/ ((a_pre < 0) /\ forall (i_4: Z) , ((0 <= i_4) -> (((i_4 * i_4 ) * i_4 ) <> (-a_pre)))))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i_5: Z) (abs_a: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) > abs_a)) (PreH2 : (0 <= abs_a)) (PreH3 : (abs_a <= 2146689000)) (PreH4 : (a_pre < 0)) (PreH5 : (abs_a = (-a_pre))) (PreH6 : (0 <= i_5)) (PreH7 : (i_5 <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> abs_a))) ,
  TT && emp 
|--
  “ ((0 = 0) -> (((0 <= a_pre) /\ forall (i_3: Z) , ((0 <= i_3) -> (((i_3 * i_3 ) * i_3 ) <> a_pre))) \/ ((a_pre < 0) /\ forall (i_4: Z) , ((0 <= i_4) -> (((i_4 * i_4 ) * i_4 ) <> (-a_pre)))))) ”
  &&  emp
).

Definition p077_iscuber_return_wit_2_split_goal_1 := 
forall (a_pre: Z) (i_5: Z) (abs_a: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) > abs_a)) (PreH2 : (0 <= abs_a)) (PreH3 : (abs_a <= 2146689000)) (PreH4 : (a_pre < 0)) (PreH5 : (abs_a = (-a_pre))) (PreH6 : (0 <= i_5)) (PreH7 : (i_5 <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> abs_a))) ,
  ((0 = 0) -> (((0 <= a_pre) /\ forall (i_3: Z) , ((0 <= i_3) -> (((i_3 * i_3 ) * i_3 ) <> a_pre))) \/ ((a_pre < 0) /\ forall (i_4: Z) , ((0 <= i_4) -> (((i_4 * i_4 ) * i_4 ) <> (-a_pre))))))
.

Definition p077_iscuber_return_wit_3 := 
(
forall (a_pre: Z) (i: Z) (i_2: Z) (i_5: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) = a_pre)) (PreH2 : (((i_5 * i_5 ) * i_5 ) <= a_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= 2146689000)) (PreH5 : (0 <= a_pre)) (PreH6 : (0 <= i_5)) (PreH7 : (i_5 <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> a_pre))) ,
  TT && emp 
|--
  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ ((1 = 1) -> (((0 <= a_pre) /\ exists (i: Z) , ((0 <= i) /\ (((i * i ) * i ) = a_pre))) \/ ((a_pre < 0) /\ exists (i_2: Z) , ((0 <= i_2) /\ (((i_2 * i_2 ) * i_2 ) = (-a_pre)))))) ” 
  &&  “ ((1 = 0) -> (((0 <= a_pre) /\ forall (i_3: Z) , ((0 <= i_3) -> (((i_3 * i_3 ) * i_3 ) <> a_pre))) \/ ((a_pre < 0) /\ forall (i_4: Z) , ((0 <= i_4) -> (((i_4 * i_4 ) * i_4 ) <> (-a_pre)))))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (i_2: Z) (i_5: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) = a_pre)) (PreH2 : (((i_5 * i_5 ) * i_5 ) <= a_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= 2146689000)) (PreH5 : (0 <= a_pre)) (PreH6 : (0 <= i_5)) (PreH7 : (i_5 <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> a_pre))) ,
  TT && emp 
|--
  “ ((1 = 1) -> (((0 <= a_pre) /\ exists (i: Z) , ((0 <= i) /\ (((i * i ) * i ) = a_pre))) \/ ((a_pre < 0) /\ exists (i_2: Z) , ((0 <= i_2) /\ (((i_2 * i_2 ) * i_2 ) = (-a_pre)))))) ”
  &&  emp
).

Definition p077_iscuber_return_wit_3_split_goal_1 := 
forall (a_pre: Z) (i: Z) (i_2: Z) (i_5: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) = a_pre)) (PreH2 : (((i_5 * i_5 ) * i_5 ) <= a_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= 2146689000)) (PreH5 : (0 <= a_pre)) (PreH6 : (0 <= i_5)) (PreH7 : (i_5 <= 1290)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> a_pre))) ,
  ((1 = 1) -> (((0 <= a_pre) /\ exists (i: Z) , ((0 <= i) /\ (((i * i ) * i ) = a_pre))) \/ ((a_pre < 0) /\ exists (i_2: Z) , ((0 <= i_2) /\ (((i_2 * i_2 ) * i_2 ) = (-a_pre))))))
.

Definition p077_iscuber_return_wit_4 := 
(
forall (a_pre: Z) (i: Z) (i_2: Z) (i_5: Z) (abs_a: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) = abs_a)) (PreH2 : (((i_5 * i_5 ) * i_5 ) <= abs_a)) (PreH3 : (0 <= abs_a)) (PreH4 : (abs_a <= 2146689000)) (PreH5 : (a_pre < 0)) (PreH6 : (abs_a = (-a_pre))) (PreH7 : (0 <= i_5)) (PreH8 : (i_5 <= 1290)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> abs_a))) ,
  TT && emp 
|--
  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ ((1 = 1) -> (((0 <= a_pre) /\ exists (i: Z) , ((0 <= i) /\ (((i * i ) * i ) = a_pre))) \/ ((a_pre < 0) /\ exists (i_2: Z) , ((0 <= i_2) /\ (((i_2 * i_2 ) * i_2 ) = (-a_pre)))))) ” 
  &&  “ ((1 = 0) -> (((0 <= a_pre) /\ forall (i_3: Z) , ((0 <= i_3) -> (((i_3 * i_3 ) * i_3 ) <> a_pre))) \/ ((a_pre < 0) /\ forall (i_4: Z) , ((0 <= i_4) -> (((i_4 * i_4 ) * i_4 ) <> (-a_pre)))))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (i_2: Z) (i_5: Z) (abs_a: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) = abs_a)) (PreH2 : (((i_5 * i_5 ) * i_5 ) <= abs_a)) (PreH3 : (0 <= abs_a)) (PreH4 : (abs_a <= 2146689000)) (PreH5 : (a_pre < 0)) (PreH6 : (abs_a = (-a_pre))) (PreH7 : (0 <= i_5)) (PreH8 : (i_5 <= 1290)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> abs_a))) ,
  TT && emp 
|--
  “ ((1 = 1) -> (((0 <= a_pre) /\ exists (i: Z) , ((0 <= i) /\ (((i * i ) * i ) = a_pre))) \/ ((a_pre < 0) /\ exists (i_2: Z) , ((0 <= i_2) /\ (((i_2 * i_2 ) * i_2 ) = (-a_pre)))))) ”
  &&  emp
).

Definition p077_iscuber_return_wit_4_split_goal_1 := 
forall (a_pre: Z) (i: Z) (i_2: Z) (i_5: Z) (abs_a: Z) (PreH1 : (((i_5 * i_5 ) * i_5 ) = abs_a)) (PreH2 : (((i_5 * i_5 ) * i_5 ) <= abs_a)) (PreH3 : (0 <= abs_a)) (PreH4 : (abs_a <= 2146689000)) (PreH5 : (a_pre < 0)) (PreH6 : (abs_a = (-a_pre))) (PreH7 : (0 <= i_5)) (PreH8 : (i_5 <= 1290)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i_5)) -> (((k * k ) * k ) <> abs_a))) ,
  ((1 = 1) -> (((0 <= a_pre) /\ exists (i: Z) , ((0 <= i) /\ (((i * i ) * i ) = a_pre))) \/ ((a_pre < 0) /\ exists (i_2: Z) , ((0 <= i_2) /\ (((i_2 * i_2 ) * i_2 ) = (-a_pre))))))
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p077_iscuber_safety_wit_1 : p077_iscuber_safety_wit_1.
Axiom proof_of_p077_iscuber_safety_wit_2 : p077_iscuber_safety_wit_2.
Axiom proof_of_p077_iscuber_safety_wit_3 : p077_iscuber_safety_wit_3.
Axiom proof_of_p077_iscuber_safety_wit_4 : p077_iscuber_safety_wit_4.
Axiom proof_of_p077_iscuber_safety_wit_5 : p077_iscuber_safety_wit_5.
Axiom proof_of_p077_iscuber_safety_wit_6 : p077_iscuber_safety_wit_6.
Axiom proof_of_p077_iscuber_safety_wit_7 : p077_iscuber_safety_wit_7.
Axiom proof_of_p077_iscuber_safety_wit_8 : p077_iscuber_safety_wit_8.
Axiom proof_of_p077_iscuber_safety_wit_9 : p077_iscuber_safety_wit_9.
Axiom proof_of_p077_iscuber_safety_wit_10 : p077_iscuber_safety_wit_10.
Axiom proof_of_p077_iscuber_safety_wit_11 : p077_iscuber_safety_wit_11.
Axiom proof_of_p077_iscuber_safety_wit_12 : p077_iscuber_safety_wit_12.
Axiom proof_of_p077_iscuber_safety_wit_13 : p077_iscuber_safety_wit_13.
Axiom proof_of_p077_iscuber_safety_wit_14 : p077_iscuber_safety_wit_14.
Axiom proof_of_p077_iscuber_safety_wit_15 : p077_iscuber_safety_wit_15.
Axiom proof_of_p077_iscuber_safety_wit_16 : p077_iscuber_safety_wit_16.
Axiom proof_of_p077_iscuber_safety_wit_17 : p077_iscuber_safety_wit_17.
Axiom proof_of_p077_iscuber_safety_wit_18 : p077_iscuber_safety_wit_18.
Axiom proof_of_p077_iscuber_entail_wit_1_1 : p077_iscuber_entail_wit_1_1.
Axiom proof_of_p077_iscuber_entail_wit_1_2 : p077_iscuber_entail_wit_1_2.
Axiom proof_of_p077_iscuber_entail_wit_2_1 : p077_iscuber_entail_wit_2_1.
Axiom proof_of_p077_iscuber_entail_wit_2_2 : p077_iscuber_entail_wit_2_2.
Axiom proof_of_p077_iscuber_return_wit_1 : p077_iscuber_return_wit_1.
Axiom proof_of_p077_iscuber_return_wit_2 : p077_iscuber_return_wit_2.
Axiom proof_of_p077_iscuber_return_wit_3 : p077_iscuber_return_wit_3.
Axiom proof_of_p077_iscuber_return_wit_4 : p077_iscuber_return_wit_4.

End VC_Correct.
