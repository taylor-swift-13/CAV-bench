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
Require Import p005_intersperse.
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
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH3 : ((Zlength (l)) = numbers_size_pre)) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre (intersperse_size (numbers_size_pre)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p005_intersperse_safety_wit_2 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH3 : ((Zlength (l)) = numbers_size_pre)) ,
  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre (intersperse_size (numbers_size_pre)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p005_intersperse_safety_wit_3 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre ((2 * numbers_size_pre ) - 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p005_intersperse_safety_wit_4 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.undef_seg out_pre (0 + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p005_intersperse_safety_wit_5 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.undef_seg out_pre (0 + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p005_intersperse_safety_wit_6 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (0 + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p005_intersperse_safety_wit_7 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 (k + 1 ) (app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (k + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p005_intersperse_safety_wit_8 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 (k + 1 ) (app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (k + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p005_intersperse_safety_wit_9 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 ((k + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre ((k + 1 ) + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p005_intersperse_safety_wit_10 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 ((k + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre ((k + 1 ) + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p005_intersperse_safety_wit_11 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 ((k + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre ((k + 1 ) + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "delimeter" ) )) # Int  |-> delimeter_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p005_intersperse_entail_wit_1 := 
(
forall (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (PreH1 : (numbers_size_pre <> 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre (intersperse_size (numbers_size_pre)) )
|--
  “ (0 = 0) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (((2 * numbers_size_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = numbers_size_pre) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre ((2 * numbers_size_pre ) - 1 ) )
) \/
(
forall (out_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (PreH1 : (numbers_size_pre <> 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.undef_full out_pre (intersperse_size (numbers_size_pre)) )
|--
  (IntArray.undef_full out_pre ((2 * numbers_size_pre ) - 1 ) )
).

Definition p005_intersperse_entail_wit_1_split_goal_spatial := 
forall (out_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (PreH1 : (numbers_size_pre <> 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.undef_full out_pre (intersperse_size (numbers_size_pre)) )
|--
  (IntArray.undef_full out_pre ((2 * numbers_size_pre ) - 1 ) )
.

Definition p005_intersperse_entail_wit_2 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.undef_seg out_pre (0 + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (0 < numbers_size_pre) ” 
  &&  “ (((2 * numbers_size_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = numbers_size_pre) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= numbers_size_pre) ” 
  &&  “ ((k + 1 ) = ((2 * 1 ) - 1 )) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 (k + 1 ) (intersperse_list ((sublist (0) (1) (l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre (k + 1 ) ((2 * numbers_size_pre ) - 1 ) )
) \/
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : ((Znth 0 l 0) <= INT_MAX)) (PreH2 : ((Znth 0 l 0) >= INT_MIN)) (PreH3 : (k = 0)) (PreH4 : (0 < numbers_size_pre)) (PreH5 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH6 : ((Zlength (l)) = numbers_size_pre)) ,
  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
|--
  (IntArray.seg out_pre 0 (k + 1 ) (intersperse_list ((sublist (0) (1) (l))) (delimeter_pre)) )
).

Definition p005_intersperse_entail_wit_2_split_goal_spatial := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : ((Znth 0 l 0) <= INT_MAX)) (PreH2 : ((Znth 0 l 0) >= INT_MIN)) (PreH3 : (k = 0)) (PreH4 : (0 < numbers_size_pre)) (PreH5 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH6 : ((Zlength (l)) = numbers_size_pre)) ,
  (((out_pre + (k * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
|--
  (IntArray.seg out_pre 0 (k + 1 ) (intersperse_list ((sublist (0) (1) (l))) (delimeter_pre)) )
.

Definition p005_intersperse_entail_wit_3 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 ((k + 1 ) + 1 ) (app ((app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre ((k + 1 ) + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (0 < numbers_size_pre) ” 
  &&  “ (((2 * numbers_size_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = numbers_size_pre) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ (((k + 1 ) + 1 ) = ((2 * (i + 1 ) ) - 1 )) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 ((k + 1 ) + 1 ) (intersperse_list ((sublist (0) ((i + 1 )) (l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre ((k + 1 ) + 1 ) ((2 * numbers_size_pre ) - 1 ) )
) \/
(
forall (delimeter_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  TT && emp 
|--
  “ ((app ((app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i l 0)) ((@nil Z))))) = (intersperse_list ((sublist (0) ((i + 1 )) (l))) (delimeter_pre))) ”
  &&  emp
).

Definition p005_intersperse_entail_wit_3_split_goal_1 := 
forall (delimeter_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  ((app ((app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z)))))) ((cons ((Znth i l 0)) ((@nil Z))))) = (intersperse_list ((sublist (0) ((i + 1 )) (l))) (delimeter_pre)))
.

Definition p005_intersperse_return_wit_1 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (PreH1 : (numbers_size_pre = 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre (intersperse_size (numbers_size_pre)) )
|--
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.full out_pre (intersperse_size (numbers_size_pre)) (intersperse_list (l) (delimeter_pre)) )
) \/
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (PreH1 : (numbers_size_pre = 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.undef_full out_pre (intersperse_size (numbers_size_pre)) )
|--
  (IntArray.full out_pre (intersperse_size (numbers_size_pre)) (intersperse_list (l) (delimeter_pre)) )
).

Definition p005_intersperse_return_wit_1_split_goal_spatial := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (PreH1 : (numbers_size_pre = 0)) (PreH2 : (0 <= numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.undef_full out_pre (intersperse_size (numbers_size_pre)) )
|--
  (IntArray.full out_pre (intersperse_size (numbers_size_pre)) (intersperse_list (l) (delimeter_pre)) )
.

Definition p005_intersperse_return_wit_2 := 
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i >= numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 k (intersperse_list ((sublist (0) (i) (l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre k ((2 * numbers_size_pre ) - 1 ) )
|--
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.full out_pre (intersperse_size (numbers_size_pre)) (intersperse_list (l) (delimeter_pre)) )
) \/
(
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i >= numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 k (intersperse_list ((sublist (0) (i) (l))) (delimeter_pre)) )
|--
  (IntArray.full out_pre (intersperse_size (numbers_size_pre)) (intersperse_list (l) (delimeter_pre)) )
).

Definition p005_intersperse_return_wit_2_split_goal_spatial := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i >= numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 k (intersperse_list ((sublist (0) (i) (l))) (delimeter_pre)) )
|--
  (IntArray.full out_pre (intersperse_size (numbers_size_pre)) (intersperse_list (l) (delimeter_pre)) )
.

Definition p005_intersperse_partial_solve_wit_1 := 
forall (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre ((2 * numbers_size_pre ) - 1 ) )
|--
  “ (k = 0) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (((2 * numbers_size_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = numbers_size_pre) ”
  &&  (((numbers_pre + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.missing_i numbers_pre 0 0 numbers_size_pre l )
  **  (IntArray.undef_full out_pre ((2 * numbers_size_pre ) - 1 ) )
.

Definition p005_intersperse_partial_solve_wit_2 := 
forall (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (PreH1 : (k = 0)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre ((2 * numbers_size_pre ) - 1 ) )
|--
  “ (k = 0) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (((2 * numbers_size_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = numbers_size_pre) ”
  &&  (((out_pre + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i out_pre k 0 ((2 * numbers_size_pre ) - 1 ) )
  **  (IntArray.full numbers_pre numbers_size_pre l )
.

Definition p005_intersperse_partial_solve_wit_3 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 k (intersperse_list ((sublist (0) (i) (l))) (delimeter_pre)) )
  **  (IntArray.undef_seg out_pre k ((2 * numbers_size_pre ) - 1 ) )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (((2 * numbers_size_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = numbers_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (k = ((2 * i ) - 1 )) ”
  &&  (((out_pre + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_pre (k + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 k (intersperse_list ((sublist (0) (i) (l))) (delimeter_pre)) )
.

Definition p005_intersperse_partial_solve_wit_4 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.seg out_pre 0 (k + 1 ) (app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (k + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (((2 * numbers_size_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = numbers_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (k = ((2 * i ) - 1 )) ”
  &&  (((numbers_pre + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre l )
  **  (IntArray.seg out_pre 0 (k + 1 ) (app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (k + 1 ) ((2 * numbers_size_pre ) - 1 ) )
.

Definition p005_intersperse_partial_solve_wit_5 := 
forall (out_pre: Z) (delimeter_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 < numbers_size_pre)) (PreH3 : (((2 * numbers_size_pre ) - 1 ) <= INT_MAX)) (PreH4 : ((Zlength (l)) = numbers_size_pre)) (PreH5 : (1 <= i)) (PreH6 : (i <= numbers_size_pre)) (PreH7 : (k = ((2 * i ) - 1 ))) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 (k + 1 ) (app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (k + 1 ) ((2 * numbers_size_pre ) - 1 ) )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 < numbers_size_pre) ” 
  &&  “ (((2 * numbers_size_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = numbers_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (k = ((2 * i ) - 1 )) ”
  &&  (((out_pre + ((k + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_pre ((k + 1 ) + 1 ) ((2 * numbers_size_pre ) - 1 ) )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 (k + 1 ) (app ((intersperse_list ((sublist (0) (i) (l))) (delimeter_pre))) ((cons (delimeter_pre) ((@nil Z))))) )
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
Axiom proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Axiom proof_of_p005_intersperse_return_wit_2 : p005_intersperse_return_wit_2.
Axiom proof_of_p005_intersperse_partial_solve_wit_1 : p005_intersperse_partial_solve_wit_1.
Axiom proof_of_p005_intersperse_partial_solve_wit_2 : p005_intersperse_partial_solve_wit_2.
Axiom proof_of_p005_intersperse_partial_solve_wit_3 : p005_intersperse_partial_solve_wit_3.
Axiom proof_of_p005_intersperse_partial_solve_wit_4 : p005_intersperse_partial_solve_wit_4.
Axiom proof_of_p005_intersperse_partial_solve_wit_5 : p005_intersperse_partial_solve_wit_5.

End VC_Correct.
