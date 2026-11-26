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
Require Import SimpleC.EE.CAV.verify_20260718_115627v_p005_intersperse.p005_intersperse_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p005_intersperse -----*)

Definition p005_intersperse_safety_wit_1 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre <= 1073741824)) (PreH3 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH4 : ((numbers_size_pre = 0) -> (out_len = 0))) (PreH5 : ((0 < numbers_size_pre) -> (out_len = ((2 * numbers_size_pre ) - 1 )))) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p005_intersperse_safety_wit_2 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre <= 1073741824)) (PreH3 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH4 : ((numbers_size_pre = 0) -> (out_len = 0))) (PreH5 : ((0 < numbers_size_pre) -> (out_len = ((2 * numbers_size_pre ) - 1 )))) ,
  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p005_intersperse_safety_wit_3 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p005_intersperse_safety_wit_4 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.undef_seg out_pre (0 + 1 ) out_len )
  **  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 numbers_l 0))
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p005_intersperse_safety_wit_5 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.undef_seg out_pre (0 + 1 ) out_len )
  **  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 numbers_l 0))
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p005_intersperse_safety_wit_6 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (0 + 1 ) out_len )
  **  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 numbers_l 0))
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p005_intersperse_safety_wit_7 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 (((2 * i ) - 1 ) + 1 ) (app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (((2 * i ) - 1 ) + 1 ) out_len )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p005_intersperse_safety_wit_8 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 (((2 * i ) - 1 ) + 1 ) (app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (((2 * i ) - 1 ) + 1 ) out_len )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p005_intersperse_safety_wit_9 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 ((((2 * i ) - 1 ) + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i numbers_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre ((((2 * i ) - 1 ) + 1 ) + 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p005_intersperse_safety_wit_10 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 ((((2 * i ) - 1 ) + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i numbers_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre ((((2 * i ) - 1 ) + 1 ) + 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p005_intersperse_safety_wit_11 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 ((((2 * i ) - 1 ) + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i numbers_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre ((((2 * i ) - 1 ) + 1 ) + 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p005_intersperse_entail_wit_1 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (PreH1 : (numbers_size_pre = 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH5 : ((numbers_size_pre = 0) -> (out_len = 0))) (PreH6 : ((0 < numbers_size_pre) -> (out_len = ((2 * numbers_size_pre ) - 1 )))) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
|--
  “ (0 = 0) ” 
  &&  “ (numbers_size_pre = 0) ” 
  &&  “ (out_len = 0) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.full out_pre out_len (intersperse_list (numbers_l) (delimeter_pre)) )
) \/
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (PreH1 : (numbers_size_pre = 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH5 : ((numbers_size_pre = 0) -> (out_len = 0))) (PreH6 : ((0 < numbers_size_pre) -> (out_len = ((2 * numbers_size_pre ) - 1 )))) ,
  (IntArray.undef_full out_pre out_len )
|--
  “ ((intersperse_list (numbers_l) (delimeter_pre)) = (@nil Z)) ”
  &&  emp
).

Definition p005_intersperse_entail_wit_1_split_goal_1 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (PreH1 : (numbers_size_pre = 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH5 : ((numbers_size_pre = 0) -> (out_len = 0))) (PreH6 : ((0 < numbers_size_pre) -> (out_len = ((2 * numbers_size_pre ) - 1 )))) ,
  (IntArray.undef_full out_pre out_len )
|--
  “ ((intersperse_list (numbers_l) (delimeter_pre)) = (@nil Z)) ”
.

Definition p005_intersperse_entail_wit_1_split_goal_spatial := 
forall (out_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (PreH1 : (numbers_size_pre = 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH5 : ((numbers_size_pre = 0) -> (out_len = 0))) (PreH6 : ((0 < numbers_size_pre) -> (out_len = ((2 * numbers_size_pre ) - 1 )))) ,
  (IntArray.undef_full out_pre out_len )
|--
  TT && emp 
.

Definition p005_intersperse_entail_wit_2 := 
forall (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (PreH1 : (numbers_size_pre <> 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH5 : ((numbers_size_pre = 0) -> (out_len = 0))) (PreH6 : ((0 < numbers_size_pre) -> (out_len = ((2 * numbers_size_pre ) - 1 )))) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
|--
  “ (0 = 0) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
.

Definition p005_intersperse_entail_wit_3 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.undef_seg out_pre (0 + 1 ) out_len )
  **  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 numbers_l 0))
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  “ ((k + 1 ) = 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (IntArray.seg out_pre 0 1 (intersperse_list ((sublist (0) (1) (numbers_l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre 1 out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
) \/
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : ((Znth 0 numbers_l 0) <= INT_MAX)) (PreH2 : ((Znth 0 numbers_l 0) >= INT_MIN)) (PreH3 : (k = 0)) (PreH4 : (0 < numbers_size_pre)) (PreH5 : (numbers_size_pre <= 1073741824)) (PreH6 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH7 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 numbers_l 0))
|--
  (IntArray.seg out_pre 0 1 (intersperse_list ((sublist (0) (1) (numbers_l))) (delimeter_pre)) )
).

Definition p005_intersperse_entail_wit_3_split_goal_spatial := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : ((Znth 0 numbers_l 0) <= INT_MAX)) (PreH2 : ((Znth 0 numbers_l 0) >= INT_MIN)) (PreH3 : (k = 0)) (PreH4 : (0 < numbers_size_pre)) (PreH5 : (numbers_size_pre <= 1073741824)) (PreH6 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH7 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 numbers_l 0))
|--
  (IntArray.seg out_pre 0 1 (intersperse_list ((sublist (0) (1) (numbers_l))) (delimeter_pre)) )
.

Definition p005_intersperse_entail_wit_4 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (k = 1)) (PreH2 : (i = 1)) (PreH3 : (0 < numbers_size_pre)) (PreH4 : (numbers_size_pre <= 1073741824)) (PreH5 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 1 (intersperse_list ((sublist (0) (1) (numbers_l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre 1 out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  “ (1 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (k = ((2 * i ) - 1 )) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (((2 * i ) - 1 ) <= out_len) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (IntArray.seg out_pre 0 ((2 * i ) - 1 ) (intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre ((2 * i ) - 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
) \/
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (k = 1)) (PreH2 : (i = 1)) (PreH3 : (0 < numbers_size_pre)) (PreH4 : (numbers_size_pre <= 1073741824)) (PreH5 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 1 (intersperse_list ((sublist (0) (1) (numbers_l))) (delimeter_pre)) )
|--
  (IntArray.seg out_pre 0 ((2 * i ) - 1 ) (intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre)) )
).

Definition p005_intersperse_entail_wit_4_split_goal_spatial := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (k = 1)) (PreH2 : (i = 1)) (PreH3 : (0 < numbers_size_pre)) (PreH4 : (numbers_size_pre <= 1073741824)) (PreH5 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 1 (intersperse_list ((sublist (0) (1) (numbers_l))) (delimeter_pre)) )
|--
  (IntArray.seg out_pre 0 ((2 * i ) - 1 ) (intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre)) )
.

Definition p005_intersperse_entail_wit_5 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 ((((2 * i ) - 1 ) + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i numbers_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre ((((2 * i ) - 1 ) + 1 ) + 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ (((k + 1 ) + 1 ) = ((2 * (i + 1 ) ) - 1 )) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (((2 * (i + 1 ) ) - 1 ) <= out_len) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (IntArray.seg out_pre 0 ((2 * (i + 1 ) ) - 1 ) (intersperse_list ((sublist (0) ((i + 1 )) (numbers_l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre ((2 * (i + 1 ) ) - 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
) \/
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 ((((2 * i ) - 1 ) + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i numbers_l 0)) ((@nil Z))))) )
|--
  (IntArray.seg out_pre 0 ((2 * (i + 1 ) ) - 1 ) (intersperse_list ((sublist (0) ((i + 1 )) (numbers_l))) (delimeter_pre)) )
).

Definition p005_intersperse_entail_wit_5_split_goal_spatial := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 ((((2 * i ) - 1 ) + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i numbers_l 0)) ((@nil Z))))) )
|--
  (IntArray.seg out_pre 0 ((2 * (i + 1 ) ) - 1 ) (intersperse_list ((sublist (0) ((i + 1 )) (numbers_l))) (delimeter_pre)) )
.

Definition p005_intersperse_entail_wit_6 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i >= numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg out_pre 0 ((2 * i ) - 1 ) (intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre ((2 * i ) - 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  “ (i = numbers_size_pre) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  ((( &( "k" ) )) # Int  |-> out_len)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.full out_pre out_len (intersperse_list (numbers_l) (delimeter_pre)) )
) \/
(
forall (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i >= numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  TT && emp 
|--
  “ ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre)) = (intersperse_list (numbers_l) (delimeter_pre))) ”
  &&  emp
).

Definition p005_intersperse_entail_wit_6_split_goal_1 := 
forall (delimeter_pre: Z) (numbers_size_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i >= numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre)) = (intersperse_list (numbers_l) (delimeter_pre)))
.

Definition p005_intersperse_return_wit_1 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (numbers_size_pre = 0)) (PreH3 : (out_len = 0)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.full out_pre out_len (intersperse_list (numbers_l) (delimeter_pre)) )
|--
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.full out_pre out_len (intersperse_list (numbers_l) (delimeter_pre)) )
.

Definition p005_intersperse_return_wit_2 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (i: Z) (PreH1 : (i = numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.full out_pre out_len (intersperse_list (numbers_l) (delimeter_pre)) )
|--
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.full out_pre out_len (intersperse_list (numbers_l) (delimeter_pre)) )
.

Definition p005_intersperse_partial_solve_wit_1 := 
forall (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
|--
  “ (k = 0) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (((numbers_pre + (0 * sizeof(INT)))) # Int  |-> (Znth 0 numbers_l 0))
  **  (IntArray.missing_i numbers_pre 0 0 numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
.

Definition p005_intersperse_partial_solve_wit_2 := 
forall (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (numbers_size_pre <= 1073741824)) (PreH4 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_len )
|--
  “ (k = 0) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (((out_pre + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out_pre k 0 out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
.

Definition p005_intersperse_partial_solve_wit_3 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 ((2 * i ) - 1 ) (intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre ((2 * i ) - 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (k = ((2 * i ) - 1 )) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (((2 * i ) - 1 ) <= out_len) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (((out_pre + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out_pre k ((2 * i ) - 1 ) out_len )
  **  (IntArray.seg out_pre 0 ((2 * i ) - 1 ) (intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre)) )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
.

Definition p005_intersperse_partial_solve_wit_4 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.seg out_pre 0 (((2 * i ) - 1 ) + 1 ) (app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (((2 * i ) - 1 ) + 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (k = ((2 * i ) - 1 )) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (((2 * i ) - 1 ) <= out_len) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (((numbers_pre + (i * sizeof(INT)))) # Int  |-> (Znth i numbers_l 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 (((2 * i ) - 1 ) + 1 ) (app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (((2 * i ) - 1 ) + 1 ) out_len )
.

Definition p005_intersperse_partial_solve_wit_5 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_len: Z) (numbers_l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (k = ((2 * i ) - 1 ))) (PreH5 : (0 < numbers_size_pre)) (PreH6 : (numbers_size_pre <= 1073741824)) (PreH7 : (0 < numbers_size_pre)) (PreH8 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH9 : (out_len = ((2 * numbers_size_pre ) - 1 ))) (PreH10 : (((2 * i ) - 1 ) <= out_len)) (PreH11 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH12 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 (((2 * i ) - 1 ) + 1 ) (app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (((2 * i ) - 1 ) + 1 ) out_len )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (k = ((2 * i ) - 1 )) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1073741824) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (out_len = ((2 * numbers_size_pre ) - 1 )) ” 
  &&  “ (((2 * i ) - 1 ) <= out_len) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ”
  &&  (((out_pre + ((k + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out_pre (k + 1 ) (((2 * i ) - 1 ) + 1 ) out_len )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 (((2 * i ) - 1 ) + 1 ) (app ((intersperse_list ((sublist (0) (i) (numbers_l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p005_intersperse_safety_wit_1 : p005_intersperse_safety_wit_1.
Axiom proof_of_p005_intersperse_safety_wit_2 : p005_intersperse_safety_wit_2.
Axiom proof_of_p005_intersperse_safety_wit_3 : p005_intersperse_safety_wit_3.
Axiom proof_of_p005_intersperse_safety_wit_4 : p005_intersperse_safety_wit_4.
Axiom proof_of_p005_intersperse_safety_wit_5 : p005_intersperse_safety_wit_5.
Axiom proof_of_p005_intersperse_safety_wit_6 : p005_intersperse_safety_wit_6.
Axiom proof_of_p005_intersperse_safety_wit_7 : p005_intersperse_safety_wit_7.
Axiom proof_of_p005_intersperse_safety_wit_8 : p005_intersperse_safety_wit_8.
Axiom proof_of_p005_intersperse_safety_wit_9 : p005_intersperse_safety_wit_9.
Axiom proof_of_p005_intersperse_safety_wit_10 : p005_intersperse_safety_wit_10.
Axiom proof_of_p005_intersperse_safety_wit_11 : p005_intersperse_safety_wit_11.
Axiom proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Axiom proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Axiom proof_of_p005_intersperse_entail_wit_3 : p005_intersperse_entail_wit_3.
Axiom proof_of_p005_intersperse_entail_wit_4 : p005_intersperse_entail_wit_4.
Axiom proof_of_p005_intersperse_entail_wit_5 : p005_intersperse_entail_wit_5.
Axiom proof_of_p005_intersperse_entail_wit_6 : p005_intersperse_entail_wit_6.
Axiom proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Axiom proof_of_p005_intersperse_return_wit_2 : p005_intersperse_return_wit_2.
Axiom proof_of_p005_intersperse_partial_solve_wit_1 : p005_intersperse_partial_solve_wit_1.
Axiom proof_of_p005_intersperse_partial_solve_wit_2 : p005_intersperse_partial_solve_wit_2.
Axiom proof_of_p005_intersperse_partial_solve_wit_3 : p005_intersperse_partial_solve_wit_3.
Axiom proof_of_p005_intersperse_partial_solve_wit_4 : p005_intersperse_partial_solve_wit_4.
Axiom proof_of_p005_intersperse_partial_solve_wit_5 : p005_intersperse_partial_solve_wit_5.

End VC_Correct.
