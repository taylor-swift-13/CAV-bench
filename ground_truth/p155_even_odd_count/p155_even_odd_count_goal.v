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
Require Import p155_even_odd_count.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function abs -----*)

Definition abs_safety_wit_1 := 
forall (x_pre: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 := 
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (x_pre <> (INT_MIN)) ”
.

Definition abs_return_wit_1 := 
(
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
) \/
(
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
).

Definition abs_return_wit_1_split_goal_1 := 
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  (x_pre = (Zabs (x_pre)))
.

Definition abs_return_wit_2 := 
(
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
) \/
(
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
).

Definition abs_return_wit_2_split_goal_1 := 
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  ((-x_pre) = (Zabs (x_pre)))
.

(*----- Function p155_even_odd_count -----*)

Definition p155_even_odd_count_safety_wit_1 := 
forall (num_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (num_pre)))) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_2 := 
forall (num_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (num_pre)))) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) ,
  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_3 := 
forall (num_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (num_pre)))) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) ,
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_4 := 
forall (num_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (num_pre)))) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) ,
  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_5 := 
forall (num_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = (Zabs (num_pre)))) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) ,
  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_safety_wit_6 := 
forall (num_pre: Z) (d_addr_v: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 <= w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (0 <= n1)) (PreH8 : (n1 < INT_MAX)) (PreH9 : (0 <= n2)) (PreH10 : (n2 < INT_MAX)) (PreH11 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> d_addr_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_7 := 
forall (num_pre: Z) (d_addr_v: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (w > 0)) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) (PreH6 : (0 <= w)) (PreH7 : (w <= INT_MAX)) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> d_addr_v)
|--
  “ ((w <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p155_even_odd_count_safety_wit_8 := 
forall (num_pre: Z) (d_addr_v: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (w > 0)) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) (PreH6 : (0 <= w)) (PreH7 : (w <= INT_MAX)) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> d_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p155_even_odd_count_safety_wit_9 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (w > 0)) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) (PreH6 : (0 <= w)) (PreH7 : (w <= INT_MAX)) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
|--
  “ (((w % ( 10 ) ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p155_even_odd_count_safety_wit_10 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (w > 0)) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) (PreH6 : (0 <= w)) (PreH7 : (w <= INT_MAX)) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p155_even_odd_count_safety_wit_11 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (w > 0)) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) (PreH6 : (0 <= w)) (PreH7 : (w <= INT_MAX)) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_safety_wit_12 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) = 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition p155_even_odd_count_safety_wit_13 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) = 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_safety_wit_14 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) <> 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
|--
  “ ((n2 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n2 + 1 )) ”
.

Definition p155_even_odd_count_safety_wit_15 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) <> 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_safety_wit_16 := 
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ ((w <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p155_even_odd_count_safety_wit_17 := 
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p155_even_odd_count_safety_wit_18 := 
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ ((w <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p155_even_odd_count_safety_wit_19 := 
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p155_even_odd_count_safety_wit_20 := 
forall (num_pre: Z) (d_addr_v: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (w <= 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> d_addr_v)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p155_even_odd_count_safety_wit_21 := 
forall (num_pre: Z) (d_addr_v: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (w <= 0)) (PreH4 : (INT_MIN < num_pre)) (PreH5 : (num_pre < INT_MAX)) (PreH6 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH7 : (problem_155_pre num_pre )) (PreH8 : (0 <= w)) (PreH9 : (w <= INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : (0 <= n2)) (PreH13 : (n2 < INT_MAX)) (PreH14 : (digit_count_state num_pre w n2 n1 )) ,
  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> d_addr_v)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p155_even_odd_count_safety_wit_22 := 
forall (num_pre: Z) (d_addr_v: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (w <= 0)) (PreH4 : (INT_MIN < num_pre)) (PreH5 : (num_pre < INT_MAX)) (PreH6 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH7 : (problem_155_pre num_pre )) (PreH8 : (0 <= w)) (PreH9 : (w <= INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : (0 <= n2)) (PreH13 : (n2 < INT_MAX)) (PreH14 : (digit_count_state num_pre w n2 n1 )) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> d_addr_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_23 := 
forall (num_pre: Z) (d_addr_v: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (w <= 0)) (PreH4 : (INT_MIN < num_pre)) (PreH5 : (num_pre < INT_MAX)) (PreH6 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH7 : (problem_155_pre num_pre )) (PreH8 : (0 <= w)) (PreH9 : (w <= INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : (0 <= n2)) (PreH13 : (n2 < INT_MAX)) (PreH14 : (digit_count_state num_pre w n2 n1 )) ,
  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> n2)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> d_addr_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_entail_wit_1_1 := 
(
forall (num_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = (Zabs (num_pre)))) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) ,
  TT && emp 
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre retval 1 0 ) ”
  &&  emp
) \/
(
forall (num_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = (Zabs (num_pre)))) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) ,
  TT && emp 
|--
  “ (digit_count_state num_pre 0 1 0 ) ”
  &&  emp
).

Definition p155_even_odd_count_entail_wit_1_1_split_goal_1 := 
forall (num_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = (Zabs (num_pre)))) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) ,
  (digit_count_state num_pre 0 1 0 )
.

Definition p155_even_odd_count_entail_wit_1_2 := 
(
forall (num_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (num_pre)))) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) ,
  TT && emp 
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre retval 0 0 ) ”
  &&  emp
) \/
(
forall (num_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (num_pre)))) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) ,
  TT && emp 
|--
  “ (digit_count_state num_pre retval 0 0 ) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition p155_even_odd_count_entail_wit_1_2_split_goal_1 := 
forall (num_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (num_pre)))) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) ,
  (digit_count_state num_pre retval 0 0 )
.

Definition p155_even_odd_count_entail_wit_1_2_split_goal_2 := 
forall (num_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zabs (num_pre)))) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) ,
  (0 <= retval)
.

Definition p155_even_odd_count_entail_wit_2 := 
(
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) = 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  TT && emp 
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 < w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ ((w % ( 10 ) ) = (w % ( 10 ) )) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ ((n1 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre (w ÷ 10 ) n2 (n1 + 1 ) ) ”
  &&  emp
) \/
(
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) = 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  TT && emp 
|--
  “ (digit_count_state num_pre (w ÷ 10 ) n2 (n1 + 1 ) ) ” 
  &&  “ ((n1 + 1 ) < INT_MAX) ”
  &&  emp
).

Definition p155_even_odd_count_entail_wit_2_split_goal_1 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) = 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  (digit_count_state num_pre (w ÷ 10 ) n2 (n1 + 1 ) )
.

Definition p155_even_odd_count_entail_wit_2_split_goal_2 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) = 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((n1 + 1 ) < INT_MAX)
.

Definition p155_even_odd_count_entail_wit_3 := 
(
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) <> 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  TT && emp 
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 < w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ ((w % ( 10 ) ) = (w % ( 10 ) )) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= (n2 + 1 )) ” 
  &&  “ ((n2 + 1 ) < INT_MAX) ” 
  &&  “ (digit_count_state num_pre (w ÷ 10 ) (n2 + 1 ) n1 ) ”
  &&  emp
) \/
(
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) <> 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  TT && emp 
|--
  “ (digit_count_state num_pre (w ÷ 10 ) (n2 + 1 ) n1 ) ” 
  &&  “ ((n2 + 1 ) < INT_MAX) ”
  &&  emp
).

Definition p155_even_odd_count_entail_wit_3_split_goal_1 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) <> 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  (digit_count_state num_pre (w ÷ 10 ) (n2 + 1 ) n1 )
.

Definition p155_even_odd_count_entail_wit_3_split_goal_2 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (((w % ( 10 ) ) % ( 2 ) ) <> 1)) (PreH2 : (w > 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((n2 + 1 ) < INT_MAX)
.

Definition p155_even_odd_count_entail_wit_4_1 := 
(
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  TT && emp 
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 <= (w ÷ 10 )) ” 
  &&  “ ((w ÷ 10 ) <= INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre (w ÷ 10 ) n2 n1 ) ”
  &&  emp
) \/
(
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  TT && emp 
|--
  “ ((w ÷ 10 ) <= INT_MAX) ” 
  &&  “ (0 <= (w ÷ 10 )) ”
  &&  emp
).

Definition p155_even_odd_count_entail_wit_4_1_split_goal_1 := 
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  ((w ÷ 10 ) <= INT_MAX)
.

Definition p155_even_odd_count_entail_wit_4_1_split_goal_2 := 
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  (0 <= (w ÷ 10 ))
.

Definition p155_even_odd_count_entail_wit_4_2 := 
(
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  TT && emp 
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 <= (w ÷ 10 )) ” 
  &&  “ ((w ÷ 10 ) <= INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre (w ÷ 10 ) n2 n1 ) ”
  &&  emp
) \/
(
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  TT && emp 
|--
  “ ((w ÷ 10 ) <= INT_MAX) ” 
  &&  “ (0 <= (w ÷ 10 )) ”
  &&  emp
).

Definition p155_even_odd_count_entail_wit_4_2_split_goal_1 := 
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  ((w ÷ 10 ) <= INT_MAX)
.

Definition p155_even_odd_count_entail_wit_4_2_split_goal_2 := 
forall (num_pre: Z) (w: Z) (d: Z) (n1: Z) (n2: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) (PreH5 : (0 < w)) (PreH6 : (w <= INT_MAX)) (PreH7 : (d = (w % ( 10 ) ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre (w ÷ 10 ) n2 n1 )) ,
  (0 <= (w ÷ 10 ))
.

Definition p155_even_odd_count_return_wit_1 := 
(
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (w <= 0)) (PreH4 : (INT_MIN < num_pre)) (PreH5 : (num_pre < INT_MAX)) (PreH6 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH7 : (problem_155_pre num_pre )) (PreH8 : (0 <= w)) (PreH9 : (w <= INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : (0 <= n2)) (PreH13 : (n2 < INT_MAX)) (PreH14 : (digit_count_state num_pre w n2 n1 )) ,
  (((retval_2 + (1 * sizeof(INT)))) # Int  |-> n1)
  **  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> n2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 2)
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = 2) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_155_spec num_pre output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full data output_size output_l )
) \/
(
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (retval_2: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (n2 >= INT_MIN)) (PreH4 : (n1 >= INT_MIN)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (w <= 0)) (PreH8 : (INT_MIN < num_pre)) (PreH9 : (num_pre < INT_MAX)) (PreH10 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH11 : (problem_155_pre num_pre )) (PreH12 : (0 <= w)) (PreH13 : (w <= INT_MAX)) (PreH14 : (0 <= n1)) (PreH15 : (n1 < INT_MAX)) (PreH16 : (0 <= n2)) (PreH17 : (n2 < INT_MAX)) (PreH18 : (digit_count_state num_pre w n2 n1 )) ,
  (((retval_2 + (1 * sizeof(INT)))) # Int  |-> n1)
  **  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> n2)
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (2 = (Zlength (output_l))) ” 
  &&  “ (problem_155_spec num_pre output_l ) ”
  &&  (IntArray.full retval_2 2 output_l )
).

Definition p155_even_odd_count_partial_solve_wit_1_pure := 
forall (num_pre: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) ,
  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
.

Definition p155_even_odd_count_partial_solve_wit_1_aux := 
forall (num_pre: Z) (PreH1 : (INT_MIN < num_pre)) (PreH2 : (num_pre < INT_MAX)) (PreH3 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH4 : (problem_155_pre num_pre )) ,
  TT && emp 
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ”
  &&  emp
.

Definition p155_even_odd_count_partial_solve_wit_1 := p155_even_odd_count_partial_solve_wit_1_pure -> p155_even_odd_count_partial_solve_wit_1_aux.

Definition p155_even_odd_count_partial_solve_wit_2 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (PreH1 : (w <= 0)) (PreH2 : (INT_MIN < num_pre)) (PreH3 : (num_pre < INT_MAX)) (PreH4 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH5 : (problem_155_pre num_pre )) (PreH6 : (0 <= w)) (PreH7 : (w <= INT_MAX)) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : (0 <= n2)) (PreH11 : (n2 < INT_MAX)) (PreH12 : (digit_count_state num_pre w n2 n1 )) ,
  TT && emp 
|--
  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre w n2 n1 ) ”
  &&  emp
.

Definition p155_even_odd_count_partial_solve_wit_3_pure := 
forall (num_pre: Z) (d_addr_v: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (w <= 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "d" ) )) # Int  |-> d_addr_v)
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ”
.

Definition p155_even_odd_count_partial_solve_wit_3_aux := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (w <= 0)) (PreH3 : (INT_MIN < num_pre)) (PreH4 : (num_pre < INT_MAX)) (PreH5 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH6 : (problem_155_pre num_pre )) (PreH7 : (0 <= w)) (PreH8 : (w <= INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (digit_count_state num_pre w n2 n1 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre w n2 n1 ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
.

Definition p155_even_odd_count_partial_solve_wit_3 := p155_even_odd_count_partial_solve_wit_3_pure -> p155_even_odd_count_partial_solve_wit_3_aux.

Definition p155_even_odd_count_partial_solve_wit_4 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (w <= 0)) (PreH4 : (INT_MIN < num_pre)) (PreH5 : (num_pre < INT_MAX)) (PreH6 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH7 : (problem_155_pre num_pre )) (PreH8 : (0 <= w)) (PreH9 : (w <= INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : (0 <= n2)) (PreH13 : (n2 < INT_MAX)) (PreH14 : (digit_count_state num_pre w n2 n1 )) ,
  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 2)
|--
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre w n2 n1 ) ”
  &&  (((retval_2 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 2)
.

Definition p155_even_odd_count_partial_solve_wit_5 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (w: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (w <= 0)) (PreH4 : (INT_MIN < num_pre)) (PreH5 : (num_pre < INT_MAX)) (PreH6 : (((Zabs (num_pre)) + 1 ) < INT_MAX)) (PreH7 : (problem_155_pre num_pre )) (PreH8 : (0 <= w)) (PreH9 : (w <= INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : (0 <= n2)) (PreH13 : (n2 < INT_MAX)) (PreH14 : (digit_count_state num_pre w n2 n1 )) ,
  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> n2)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 2)
|--
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre < INT_MAX) ” 
  &&  “ (((Zabs (num_pre)) + 1 ) < INT_MAX) ” 
  &&  “ (problem_155_pre num_pre ) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (digit_count_state num_pre w n2 n1 ) ”
  &&  (((retval_2 + (1 * sizeof(INT)))) # Int  |->_)
  **  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> n2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 2)
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_p155_even_odd_count_safety_wit_1 : p155_even_odd_count_safety_wit_1.
Axiom proof_of_p155_even_odd_count_safety_wit_2 : p155_even_odd_count_safety_wit_2.
Axiom proof_of_p155_even_odd_count_safety_wit_3 : p155_even_odd_count_safety_wit_3.
Axiom proof_of_p155_even_odd_count_safety_wit_4 : p155_even_odd_count_safety_wit_4.
Axiom proof_of_p155_even_odd_count_safety_wit_5 : p155_even_odd_count_safety_wit_5.
Axiom proof_of_p155_even_odd_count_safety_wit_6 : p155_even_odd_count_safety_wit_6.
Axiom proof_of_p155_even_odd_count_safety_wit_7 : p155_even_odd_count_safety_wit_7.
Axiom proof_of_p155_even_odd_count_safety_wit_8 : p155_even_odd_count_safety_wit_8.
Axiom proof_of_p155_even_odd_count_safety_wit_9 : p155_even_odd_count_safety_wit_9.
Axiom proof_of_p155_even_odd_count_safety_wit_10 : p155_even_odd_count_safety_wit_10.
Axiom proof_of_p155_even_odd_count_safety_wit_11 : p155_even_odd_count_safety_wit_11.
Axiom proof_of_p155_even_odd_count_safety_wit_12 : p155_even_odd_count_safety_wit_12.
Axiom proof_of_p155_even_odd_count_safety_wit_13 : p155_even_odd_count_safety_wit_13.
Axiom proof_of_p155_even_odd_count_safety_wit_14 : p155_even_odd_count_safety_wit_14.
Axiom proof_of_p155_even_odd_count_safety_wit_15 : p155_even_odd_count_safety_wit_15.
Axiom proof_of_p155_even_odd_count_safety_wit_16 : p155_even_odd_count_safety_wit_16.
Axiom proof_of_p155_even_odd_count_safety_wit_17 : p155_even_odd_count_safety_wit_17.
Axiom proof_of_p155_even_odd_count_safety_wit_18 : p155_even_odd_count_safety_wit_18.
Axiom proof_of_p155_even_odd_count_safety_wit_19 : p155_even_odd_count_safety_wit_19.
Axiom proof_of_p155_even_odd_count_safety_wit_20 : p155_even_odd_count_safety_wit_20.
Axiom proof_of_p155_even_odd_count_safety_wit_21 : p155_even_odd_count_safety_wit_21.
Axiom proof_of_p155_even_odd_count_safety_wit_22 : p155_even_odd_count_safety_wit_22.
Axiom proof_of_p155_even_odd_count_safety_wit_23 : p155_even_odd_count_safety_wit_23.
Axiom proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Axiom proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Axiom proof_of_p155_even_odd_count_entail_wit_2 : p155_even_odd_count_entail_wit_2.
Axiom proof_of_p155_even_odd_count_entail_wit_3 : p155_even_odd_count_entail_wit_3.
Axiom proof_of_p155_even_odd_count_entail_wit_4_1 : p155_even_odd_count_entail_wit_4_1.
Axiom proof_of_p155_even_odd_count_entail_wit_4_2 : p155_even_odd_count_entail_wit_4_2.
Axiom proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_1_pure : p155_even_odd_count_partial_solve_wit_1_pure.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_1 : p155_even_odd_count_partial_solve_wit_1.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_2 : p155_even_odd_count_partial_solve_wit_2.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_3_pure : p155_even_odd_count_partial_solve_wit_3_pure.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_3 : p155_even_odd_count_partial_solve_wit_3.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_4 : p155_even_odd_count_partial_solve_wit_4.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_5 : p155_even_odd_count_partial_solve_wit_5.

End VC_Correct.
