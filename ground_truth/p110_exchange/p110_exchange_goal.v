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

(*----- Function p110_exchange -----*)

Definition p110_exchange_safety_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_3 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < lst1_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst1_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= i)) (PreH16 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (((Znth i l1 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p110_exchange_safety_wit_4 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < lst1_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst1_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= i)) (PreH16 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p110_exchange_safety_wit_5 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < lst1_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst1_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= i)) (PreH16 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_6 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition p110_exchange_safety_wit_7 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p110_exchange_safety_wit_8 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> (num + 1 ))
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p110_exchange_safety_wit_9 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) <> 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p110_exchange_safety_wit_10 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) (PreH11 : (0 <= num)) (PreH12 : (num <= lst1_size_pre)) (PreH13 : (num = (count_even_upto (lst1_size_pre) (l1)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_11 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < lst2_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst2_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= (lst1_size_pre + i ))) (PreH16 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ (((Znth i l2 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p110_exchange_safety_wit_12 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < lst2_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst2_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= (lst1_size_pre + i ))) (PreH16 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p110_exchange_safety_wit_13 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < lst2_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst2_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= (lst1_size_pre + i ))) (PreH16 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_safety_wit_14 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition p110_exchange_safety_wit_15 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p110_exchange_safety_wit_16 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> (num + 1 ))
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p110_exchange_safety_wit_17 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) <> 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p110_exchange_safety_wit_18 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (num >= lst1_size_pre)) (PreH2 : (i >= lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p110_exchange_safety_wit_19 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (num < lst1_size_pre)) (PreH2 : (i >= lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p110_exchange_entail_wit_1 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst1_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (count_even_upto (0) (l1))) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) ,
  TT && emp 
|--
  “ (0 = (count_even_upto (0) (l1))) ”
  &&  emp
).

Definition p110_exchange_entail_wit_1_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) ,
  (0 = (count_even_upto (0) (l1)))
.

Definition p110_exchange_entail_wit_2_1 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst1_size_pre) ” 
  &&  “ (0 <= (num + 1 )) ” 
  &&  “ ((num + 1 ) <= (i + 1 )) ” 
  &&  “ ((num + 1 ) = (count_even_upto ((i + 1 )) (l1))) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  TT && emp 
|--
  “ ((num + 1 ) = (count_even_upto ((i + 1 )) (l1))) ”
  &&  emp
).

Definition p110_exchange_entail_wit_2_1_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  ((num + 1 ) = (count_even_upto ((i + 1 )) (l1)))
.

Definition p110_exchange_entail_wit_2_2 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) <> 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst1_size_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= (i + 1 )) ” 
  &&  “ (num = (count_even_upto ((i + 1 )) (l1))) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) <> 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  TT && emp 
|--
  “ (num = (count_even_upto ((i + 1 )) (l1))) ”
  &&  emp
).

Definition p110_exchange_entail_wit_2_2_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l1 0) % ( 2 ) ) <> 0)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst1_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= i)) (PreH17 : (num = (count_even_upto (i) (l1)))) ,
  (num = (count_even_upto ((i + 1 )) (l1)))
.

Definition p110_exchange_entail_wit_3 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst1_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= i)) (PreH16 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= lst1_size_pre) ” 
  &&  “ (num = (count_even_upto (lst1_size_pre) (l1))) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst1_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= i)) (PreH16 : (num = (count_even_upto (i) (l1)))) ,
  TT && emp 
|--
  “ (num = (count_even_upto (lst1_size_pre) (l1))) ”
  &&  emp
).

Definition p110_exchange_entail_wit_3_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst1_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= i)) (PreH16 : (num = (count_even_upto (i) (l1)))) ,
  (num = (count_even_upto (lst1_size_pre) (l1)))
.

Definition p110_exchange_entail_wit_4 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) (PreH11 : (0 <= num)) (PreH12 : (num <= lst1_size_pre)) (PreH13 : (num = (count_even_upto (lst1_size_pre) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst2_size_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= (lst1_size_pre + 0 )) ” 
  &&  “ (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (0) (l2)) )) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) (PreH11 : (0 <= num)) (PreH12 : (num <= lst1_size_pre)) (PreH13 : (num = (count_even_upto (lst1_size_pre) (l1)))) ,
  TT && emp 
|--
  “ (num = (num + (count_even_upto (0) (l2)) )) ”
  &&  emp
).

Definition p110_exchange_entail_wit_4_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (PreH1 : (0 < lst1_size_pre)) (PreH2 : (lst1_size_pre < INT_MAX)) (PreH3 : (0 < lst2_size_pre)) (PreH4 : (lst2_size_pre < INT_MAX)) (PreH5 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH6 : ((Zlength (l1)) = lst1_size_pre)) (PreH7 : ((Zlength (l2)) = lst2_size_pre)) (PreH8 : (problem_110_pre l1 l2 )) (PreH9 : (nonnegative_list l1 )) (PreH10 : (nonnegative_list l2 )) (PreH11 : (0 <= num)) (PreH12 : (num <= lst1_size_pre)) (PreH13 : (num = (count_even_upto (lst1_size_pre) (l1)))) ,
  (num = (num + (count_even_upto (0) (l2)) ))
.

Definition p110_exchange_entail_wit_5_1 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst2_size_pre) ” 
  &&  “ (0 <= (num + 1 )) ” 
  &&  “ ((num + 1 ) <= (lst1_size_pre + (i + 1 ) )) ” 
  &&  “ ((num + 1 ) = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto ((i + 1 )) (l2)) )) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  TT && emp 
|--
  “ ((num + 1 ) = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto ((i + 1 )) (l2)) )) ”
  &&  emp
).

Definition p110_exchange_entail_wit_5_1_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) = 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  ((num + 1 ) = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto ((i + 1 )) (l2)) ))
.

Definition p110_exchange_entail_wit_5_2 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) <> 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst2_pre lst2_size_pre l2 )
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
|--
  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst2_size_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= (lst1_size_pre + (i + 1 ) )) ” 
  &&  “ (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto ((i + 1 )) (l2)) )) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) <> 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  TT && emp 
|--
  “ (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto ((i + 1 )) (l2)) )) ”
  &&  emp
).

Definition p110_exchange_entail_wit_5_2_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (((Znth i l2 0) % ( 2 ) ) <> 0)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto ((i + 1 )) (l2)) ))
.

Definition p110_exchange_return_wit_1 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (num < lst1_size_pre)) (PreH2 : (i >= lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (problem_110_spec l1 l2 0 ) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (num < lst1_size_pre)) (PreH2 : (i >= lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  TT && emp 
|--
  “ (problem_110_spec l1 l2 0 ) ”
  &&  emp
).

Definition p110_exchange_return_wit_1_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (num < lst1_size_pre)) (PreH2 : (i >= lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (problem_110_spec l1 l2 0 )
.

Definition p110_exchange_return_wit_2 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (num >= lst1_size_pre)) (PreH2 : (i >= lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (problem_110_spec l1 l2 1 ) ”
  &&  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (num >= lst1_size_pre)) (PreH2 : (i >= lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  TT && emp 
|--
  “ (problem_110_spec l1 l2 1 ) ”
  &&  emp
).

Definition p110_exchange_return_wit_2_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (num >= lst1_size_pre)) (PreH2 : (i >= lst2_size_pre)) (PreH3 : (0 < lst1_size_pre)) (PreH4 : (lst1_size_pre < INT_MAX)) (PreH5 : (0 < lst2_size_pre)) (PreH6 : (lst2_size_pre < INT_MAX)) (PreH7 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH8 : ((Zlength (l1)) = lst1_size_pre)) (PreH9 : ((Zlength (l2)) = lst2_size_pre)) (PreH10 : (problem_110_pre l1 l2 )) (PreH11 : (nonnegative_list l1 )) (PreH12 : (nonnegative_list l2 )) (PreH13 : (0 <= i)) (PreH14 : (i <= lst2_size_pre)) (PreH15 : (0 <= num)) (PreH16 : (num <= (lst1_size_pre + i ))) (PreH17 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (problem_110_spec l1 l2 1 )
.

Definition p110_exchange_partial_solve_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < lst1_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst1_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= i)) (PreH16 : (num = (count_even_upto (i) (l1)))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (i < lst1_size_pre) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= i) ” 
  &&  “ (num = (count_even_upto (i) (l1))) ”
  &&  (((lst1_pre + (i * sizeof(INT)))) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i lst1_pre i 0 lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
.

Definition p110_exchange_partial_solve_wit_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < lst2_size_pre)) (PreH2 : (0 < lst1_size_pre)) (PreH3 : (lst1_size_pre < INT_MAX)) (PreH4 : (0 < lst2_size_pre)) (PreH5 : (lst2_size_pre < INT_MAX)) (PreH6 : ((lst1_size_pre + lst2_size_pre ) < INT_MAX)) (PreH7 : ((Zlength (l1)) = lst1_size_pre)) (PreH8 : ((Zlength (l2)) = lst2_size_pre)) (PreH9 : (problem_110_pre l1 l2 )) (PreH10 : (nonnegative_list l1 )) (PreH11 : (nonnegative_list l2 )) (PreH12 : (0 <= i)) (PreH13 : (i <= lst2_size_pre)) (PreH14 : (0 <= num)) (PreH15 : (num <= (lst1_size_pre + i ))) (PreH16 : (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) ))) ,
  (IntArray.full lst1_pre lst1_size_pre l1 )
  **  (IntArray.full lst2_pre lst2_size_pre l2 )
|--
  “ (i < lst2_size_pre) ” 
  &&  “ (0 < lst1_size_pre) ” 
  &&  “ (lst1_size_pre < INT_MAX) ” 
  &&  “ (0 < lst2_size_pre) ” 
  &&  “ (lst2_size_pre < INT_MAX) ” 
  &&  “ ((lst1_size_pre + lst2_size_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = lst1_size_pre) ” 
  &&  “ ((Zlength (l2)) = lst2_size_pre) ” 
  &&  “ (problem_110_pre l1 l2 ) ” 
  &&  “ (nonnegative_list l1 ) ” 
  &&  “ (nonnegative_list l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst2_size_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= (lst1_size_pre + i )) ” 
  &&  “ (num = ((count_even_upto (lst1_size_pre) (l1)) + (count_even_upto (i) (l2)) )) ”
  &&  (((lst2_pre + (i * sizeof(INT)))) # Int  |-> (Znth i l2 0))
  **  (IntArray.missing_i lst2_pre i 0 lst2_size_pre l2 )
  **  (IntArray.full lst1_pre lst1_size_pre l1 )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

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
Axiom proof_of_p110_exchange_entail_wit_4 : p110_exchange_entail_wit_4.
Axiom proof_of_p110_exchange_entail_wit_5_1 : p110_exchange_entail_wit_5_1.
Axiom proof_of_p110_exchange_entail_wit_5_2 : p110_exchange_entail_wit_5_2.
Axiom proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Axiom proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Axiom proof_of_p110_exchange_partial_solve_wit_1 : p110_exchange_partial_solve_wit_1.
Axiom proof_of_p110_exchange_partial_solve_wit_2 : p110_exchange_partial_solve_wit_2.

End VC_Correct.
