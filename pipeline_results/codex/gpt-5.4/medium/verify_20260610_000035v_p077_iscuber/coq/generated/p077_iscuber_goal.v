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
Require Import p077_iscuber.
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
forall (a_pre: Z) ,
  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "target" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_2 := 
forall (a_pre: Z) ,
  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "target" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (a_pre <> (INT_MIN)) ”
.

Definition p077_iscuber_safety_wit_3 := 
forall (a_pre: Z) ,
  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "target" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_4 := 
forall (a_pre: Z) ,
  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "target" ) )) # Int  |-> (-a_pre))
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_5 := 
forall (a_pre: Z) ,
  “ ((-a_pre) = 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "target" ) )) # Int  |-> (-a_pre))
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ False ”
.

Definition p077_iscuber_safety_wit_6 := 
forall (a_pre: Z) ,
  “ (a_pre = 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "target" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_7 := 
forall (a_pre: Z) ,
  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> (-a_pre))
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_8 := 
forall (a_pre: Z) ,
  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_9 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (((target ÷ i ) <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p077_iscuber_safety_wit_10 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (((target ÷ i ) <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p077_iscuber_safety_wit_11 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((target <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p077_iscuber_safety_wit_12 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((target <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p077_iscuber_safety_wit_13 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_14 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_15 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_16 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_17 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (((i * i ) * i ) = target) ” 
  &&  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "cube" ) )) # Int  |-> ((i * i ) * i ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_18 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (((i * i ) * i ) = target) ” 
  &&  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "cube" ) )) # Int  |-> ((i * i ) * i ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_19 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (((i * i ) * i ) <> target) ” 
  &&  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p077_iscuber_safety_wit_20 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (((i * i ) * i ) <> target) ” 
  &&  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p077_iscuber_safety_wit_21 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (i > ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_22 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (i > ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_entail_wit_1_1 := 
forall (a_pre: Z) ,
  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (1 <= 1) ” 
  &&  “ (1 <= a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ ((a_pre * a_pre ) = (a_pre * a_pre )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < 1))) \/ (((x * x ) * x ) <> a_pre)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp)
  ||
  (“ (1 <= 1) ” 
  &&  “ (1 <= a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ ((a_pre * a_pre ) = (a_pre * a_pre )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < 1))) \/ (((x * x ) * x ) <> a_pre)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp)
.

Definition p077_iscuber_entail_wit_1_2 := 
forall (a_pre: Z) ,
  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (1 <= 1) ” 
  &&  “ (1 <= (-a_pre)) ” 
  &&  “ ((-a_pre) <= INT_MAX) ” 
  &&  “ (((-a_pre) * (-a_pre) ) = (a_pre * a_pre )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < 1))) \/ (((x * x ) * x ) <> (-a_pre))) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp)
  ||
  (“ (1 <= 1) ” 
  &&  “ (1 <= (-a_pre)) ” 
  &&  “ ((-a_pre) <= INT_MAX) ” 
  &&  “ (((-a_pre) * (-a_pre) ) = (a_pre * a_pre )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < 1))) \/ (((x * x ) * x ) <> (-a_pre))) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp)
.

Definition p077_iscuber_entail_wit_2_1 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (((i * i ) * i ) <> target) ” 
  &&  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (1 <= (i + 1 )) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < (i + 1 )))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp)
  ||
  (“ (1 <= (i + 1 )) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < (i + 1 )))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp)
.

Definition p077_iscuber_entail_wit_2_2 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (((i * i ) * i ) <> target) ” 
  &&  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (1 <= (i + 1 )) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < (i + 1 )))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp)
  ||
  (“ (1 <= (i + 1 )) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < (i + 1 )))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp)
.

Definition p077_iscuber_return_wit_1 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (i > ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (0 = 0) ” 
  &&  “ (problem_77_spec a_pre false ) ”
  &&  emp)
  ||
  (“ (0 <> 0) ” 
  &&  “ (problem_77_spec a_pre true ) ”
  &&  emp)
.

Definition p077_iscuber_return_wit_2 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (i > ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (0 = 0) ” 
  &&  “ (problem_77_spec a_pre false ) ”
  &&  emp)
  ||
  (“ (0 <> 0) ” 
  &&  “ (problem_77_spec a_pre true ) ”
  &&  emp)
.

Definition p077_iscuber_return_wit_3 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (((i * i ) * i ) = target) ” 
  &&  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (1 = 0) ” 
  &&  “ (problem_77_spec a_pre false ) ”
  &&  emp)
  ||
  (“ (1 <> 0) ” 
  &&  “ (problem_77_spec a_pre true ) ”
  &&  emp)
.

Definition p077_iscuber_return_wit_4 := 
forall (a_pre: Z) (a: Z) (target: Z) (i: Z) ,
  “ (((i * i ) * i ) = target) ” 
  &&  “ (i <= ((target ÷ i ) ÷ i )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (1 <= target) ” 
  &&  “ (target <= INT_MAX) ” 
  &&  “ ((target * target ) = (a * a )) ” 
  &&  “ forall (x: Z) , (~(((1 <= x) /\ (x < i))) \/ (((x * x ) * x ) <> target)) ” 
  &&  “ ((-a_pre) <> 0) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (1 = 0) ” 
  &&  “ (problem_77_spec a_pre false ) ”
  &&  emp)
  ||
  (“ (1 <> 0) ” 
  &&  “ (problem_77_spec a_pre true ) ”
  &&  emp)
.

Definition p077_iscuber_return_wit_5 := 
forall (a_pre: Z) ,
  “ (a_pre = 0) ” 
  &&  “ (a_pre >= 0) ” 
  &&  “ (problem_77_pre a_pre ) ”
  &&  emp
|--
  (“ (1 = 0) ” 
  &&  “ (problem_77_spec a_pre false ) ”
  &&  emp)
  ||
  (“ (1 <> 0) ” 
  &&  “ (problem_77_spec a_pre true ) ”
  &&  emp)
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
Axiom proof_of_p077_iscuber_safety_wit_19 : p077_iscuber_safety_wit_19.
Axiom proof_of_p077_iscuber_safety_wit_20 : p077_iscuber_safety_wit_20.
Axiom proof_of_p077_iscuber_safety_wit_21 : p077_iscuber_safety_wit_21.
Axiom proof_of_p077_iscuber_safety_wit_22 : p077_iscuber_safety_wit_22.
Axiom proof_of_p077_iscuber_entail_wit_1_1 : p077_iscuber_entail_wit_1_1.
Axiom proof_of_p077_iscuber_entail_wit_1_2 : p077_iscuber_entail_wit_1_2.
Axiom proof_of_p077_iscuber_entail_wit_2_1 : p077_iscuber_entail_wit_2_1.
Axiom proof_of_p077_iscuber_entail_wit_2_2 : p077_iscuber_entail_wit_2_2.
Axiom proof_of_p077_iscuber_return_wit_1 : p077_iscuber_return_wit_1.
Axiom proof_of_p077_iscuber_return_wit_2 : p077_iscuber_return_wit_2.
Axiom proof_of_p077_iscuber_return_wit_3 : p077_iscuber_return_wit_3.
Axiom proof_of_p077_iscuber_return_wit_4 : p077_iscuber_return_wit_4.
Axiom proof_of_p077_iscuber_return_wit_5 : p077_iscuber_return_wit_5.

End VC_Correct.
