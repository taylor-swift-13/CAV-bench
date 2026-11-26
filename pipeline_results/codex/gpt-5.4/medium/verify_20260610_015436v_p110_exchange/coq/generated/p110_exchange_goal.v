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
Require Import p110_exchange.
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

(*----- Function p110_exchange -----*)

Definition p110_exchange_safety_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) ,
  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) ,
  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_3 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (((Znth i l1 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p110_exchange_safety_wit_4 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p110_exchange_safety_wit_5 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_6 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (((Znth i l1 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition p110_exchange_safety_wit_7 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (((Znth i l1 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p110_exchange_safety_wit_8 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (((Znth i l1 0) % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p110_exchange_safety_wit_9 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (((Znth i l1 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num" ) )) # Int  |-> (num + 1 ))
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p110_exchange_safety_wit_10 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_11 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i_2: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i: Z) ,
  “ (i < lst2_size_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i) (l2)))) )) ” 
  &&  “ (i_2 >= lst1_size) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i_2) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> num_2)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
|--
  “ (((Znth i l2 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p110_exchange_safety_wit_12 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (i_2 < lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> num_2)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p110_exchange_safety_wit_13 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (i_2 < lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> num_2)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_14 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num_2: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (((Znth i_2 l2 0) % ( 2 ) ) = 0) ” 
  &&  “ (i_2 < lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num) ” 
  &&  “ (num <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ (num_2 <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num_2 = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition p110_exchange_safety_wit_15 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (((Znth i_2 l2 0) % ( 2 ) ) = 0) ” 
  &&  “ (i_2 < lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> num_2)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p110_exchange_safety_wit_16 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i_2: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i: Z) ,
  “ (((Znth i l2 0) % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst2_size_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i) (l2)))) )) ” 
  &&  “ (i_2 >= lst1_size) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i_2) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> num_2)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p110_exchange_safety_wit_17 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i_2: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i: Z) ,
  “ (((Znth i l2 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < lst2_size_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i) (l2)))) )) ” 
  &&  “ (i_2 >= lst1_size) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i_2) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> (num_2 + 1 ))
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p110_exchange_safety_wit_18 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (num_2 >= lst1_size_2) ” 
  &&  “ (i_2 >= lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> num_2)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size_2 l2 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p110_exchange_safety_wit_19 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (num_2 < lst1_size_2) ” 
  &&  “ (i_2 >= lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_2)
  **  ((( &( "num" ) )) # Int  |-> num_2)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (IntArray.full lst1 lst1_size_2 l1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (IntArray.full lst2 lst2_size_2 l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_entail_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) ,
  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= lst1_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (0 = (count_even_list ((sublist (0) (0) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
.

Definition p110_exchange_entail_wit_2_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (((Znth i l1 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst1_size) ” 
  &&  “ (0 <= (num + 1 )) ” 
  &&  “ ((num + 1 ) <= (i + 1 )) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ ((num + 1 ) = (count_even_list ((sublist (0) ((i + 1 )) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  (IntArray.full lst2 lst2_size l2 )
.

Definition p110_exchange_entail_wit_2_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (((Znth i l1 0) % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= (i + 1 )) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) ((i + 1 )) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  (IntArray.full lst2 lst2_size l2 )
.

Definition p110_exchange_entail_wit_3 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ ((count_even_list (l1)) <= num) ” 
  &&  “ (num <= (lst1_size + 0 )) ” 
  &&  “ ((num + (lst2_size - 0 ) ) <= INT_MAX) ” 
  &&  “ (num = ((count_even_list (l1)) + (count_even_list ((sublist (0) (0) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  (IntArray.full lst2 lst2_size l2 )
.

Definition p110_exchange_entail_wit_4_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (((Znth i_2 l2 0) % ( 2 ) ) = 0) ” 
  &&  “ (i_2 < lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  (IntArray.full lst1 lst1_size_2 l1 )
|--
  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= lst2_size_2) ” 
  &&  “ (0 <= (num_2 + 1 )) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= (num_2 + 1 )) ” 
  &&  “ ((num_2 + 1 ) <= (lst1_size_2 + (i_2 + 1 ) )) ” 
  &&  “ (((num_2 + 1 ) + (lst2_size_2 - (i_2 + 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((num_2 + 1 ) = ((count_even_list (l1)) + (count_even_list ((sublist (0) ((i_2 + 1 )) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size_2 l1 )
  **  (IntArray.full lst2 lst2_size_2 l2 )
.

Definition p110_exchange_entail_wit_4_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (((Znth i_2 l2 0) % ( 2 ) ) <> 0) ” 
  &&  “ (i_2 < lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst2 lst2_size_2 l2 )
  **  (IntArray.full lst1 lst1_size_2 l1 )
|--
  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + (i_2 + 1 ) )) ” 
  &&  “ ((num_2 + (lst2_size_2 - (i_2 + 1 ) ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) ((i_2 + 1 )) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size_2 l1 )
  **  (IntArray.full lst2 lst2_size_2 l2 )
.

Definition p110_exchange_return_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (num_2 < lst1_size_2) ” 
  &&  “ (i_2 >= lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size_2 l1 )
  **  (IntArray.full lst2 lst2_size_2 l2 )
|--
  “ (problem_110_spec l1 l2 0 ) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
.

Definition p110_exchange_return_wit_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (num_2 >= lst1_size_2) ” 
  &&  “ (i_2 >= lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size_2 l1 )
  **  (IntArray.full lst2 lst2_size_2 l2 )
|--
  “ (problem_110_spec l1 l2 1 ) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
.

Definition p110_exchange_partial_solve_wit_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2: Z) (lst1: Z) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) ,
  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size l1 )
  **  (IntArray.full lst2 lst2_size l2 )
|--
  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (((lst1 + (i * sizeof(INT) ) )) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i lst1 i 0 lst1_size l1 )
  **  (IntArray.full lst2 lst2_size l2 )
.

Definition p110_exchange_partial_solve_wit_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (lst2_size: Z) (num: Z) (lst1_size: Z) (i: Z) (lst2: Z) (lst1: Z) (lst1_size_2: Z) (num_2: Z) (lst2_size_2: Z) (i_2: Z) ,
  “ (i_2 < lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (IntArray.full lst1 lst1_size_2 l1 )
  **  (IntArray.full lst2 lst2_size_2 l2 )
|--
  “ (i_2 < lst2_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= lst2_size_2) ” 
  &&  “ (0 <= num_2) ” 
  &&  “ ((Zlength (l1)) = lst1_size_2) ” 
  &&  “ ((Zlength (l2)) = lst2_size_2) ” 
  &&  “ ((count_even_list (l1)) <= num_2) ” 
  &&  “ (num_2 <= (lst1_size_2 + i_2 )) ” 
  &&  “ ((num_2 + (lst2_size_2 - i_2 ) ) <= INT_MAX) ” 
  &&  “ (num_2 = ((count_even_list (l1)) + (count_even_list ((sublist (0) (i_2) (l2)))) )) ” 
  &&  “ (i >= lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ ((Zlength (l1)) = lst1_size) ” 
  &&  “ ((Zlength (l2)) = lst2_size) ” 
  &&  “ (num = (count_even_list ((sublist (0) (i) (l1))))) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) <= INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ”
  &&  (((lst2 + (i_2 * sizeof(INT) ) )) # Int  |-> (Znth i_2 l2 0))
  **  (IntArray.missing_i lst2 i_2 0 lst2_size_2 l2 )
  **  (IntArray.full lst1 lst1_size_2 l1 )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p110_exchange_safety_wit_1 : p110_exchange_safety_wit_1.
Axiom proof_of_p110_exchange_safety_wit_2 : p110_exchange_safety_wit_2.
Axiom proof_of_p110_exchange_safety_wit_3 : p110_exchange_safety_wit_3.
Axiom proof_of_p110_exchange_safety_wit_4 : p110_exchange_safety_wit_4.
Axiom proof_of_p110_exchange_safety_wit_5 : p110_exchange_safety_wit_5.
Axiom proof_of_p110_exchange_safety_wit_6 : p110_exchange_safety_wit_6.
Axiom proof_of_p110_exchange_safety_wit_7 : p110_exchange_safety_wit_7.
Axiom proof_of_p110_exchange_safety_wit_8 : p110_exchange_safety_wit_8.
Axiom proof_of_p110_exchange_safety_wit_9 : p110_exchange_safety_wit_9.
Axiom proof_of_p110_exchange_safety_wit_10 : p110_exchange_safety_wit_10.
Axiom proof_of_p110_exchange_safety_wit_11 : p110_exchange_safety_wit_11.
Axiom proof_of_p110_exchange_safety_wit_12 : p110_exchange_safety_wit_12.
Axiom proof_of_p110_exchange_safety_wit_13 : p110_exchange_safety_wit_13.
Axiom proof_of_p110_exchange_safety_wit_14 : p110_exchange_safety_wit_14.
Axiom proof_of_p110_exchange_safety_wit_15 : p110_exchange_safety_wit_15.
Axiom proof_of_p110_exchange_safety_wit_16 : p110_exchange_safety_wit_16.
Axiom proof_of_p110_exchange_safety_wit_17 : p110_exchange_safety_wit_17.
Axiom proof_of_p110_exchange_safety_wit_18 : p110_exchange_safety_wit_18.
Axiom proof_of_p110_exchange_safety_wit_19 : p110_exchange_safety_wit_19.
Axiom proof_of_p110_exchange_entail_wit_1 : p110_exchange_entail_wit_1.
Axiom proof_of_p110_exchange_entail_wit_2_1 : p110_exchange_entail_wit_2_1.
Axiom proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Axiom proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Axiom proof_of_p110_exchange_entail_wit_4_1 : p110_exchange_entail_wit_4_1.
Axiom proof_of_p110_exchange_entail_wit_4_2 : p110_exchange_entail_wit_4_2.
Axiom proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Axiom proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Axiom proof_of_p110_exchange_partial_solve_wit_1 : p110_exchange_partial_solve_wit_1.
Axiom proof_of_p110_exchange_partial_solve_wit_2 : p110_exchange_partial_solve_wit_2.

End VC_Correct.
