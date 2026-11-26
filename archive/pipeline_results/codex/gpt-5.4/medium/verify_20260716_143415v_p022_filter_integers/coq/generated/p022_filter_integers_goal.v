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
Require Import p022_filter_integers.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p022_filter_integers -----*)

Definition p022_filter_integers_safety_wit_1 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (PreH1 : (0 <= values_size_pre)) (PreH2 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH3 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH4 : (EncodedPyValues flat )) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_2 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= values_size_pre)) (PreH3 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH4 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH5 : (EncodedPyValues flat )) ,
  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_3 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (retval: Z) (PreH1 : (0 <= values_size_pre)) (PreH2 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH3 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH4 : (EncodedPyValues flat )) ,
  (IntArray.full retval values_size_pre out_l )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_4 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= values_size_pre)) (PreH3 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH4 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH5 : (EncodedPyValues flat )) ,
  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_5 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (retval: Z) (PreH1 : (0 <= values_size_pre)) (PreH2 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH3 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH4 : (EncodedPyValues flat )) ,
  (IntArray.full retval values_size_pre out_l )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_6 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (0 <= values_size_pre)) (PreH4 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH5 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH6 : (EncodedPyValues flat )) ,
  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  “ False ”
.

Definition p022_filter_integers_safety_wit_7 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (0 <= values_size_pre)) (PreH4 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH5 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH6 : (EncodedPyValues flat )) ,
  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_8 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= values_size_pre)) (PreH3 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH4 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH5 : (EncodedPyValues flat )) ,
  (IntArray.full retval values_size_pre out_l )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_9 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= values_size_pre)) (PreH3 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH4 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH5 : (EncodedPyValues flat )) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full retval values_size_pre out_l )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_10 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (out_size: Z) (j: Z) (done: (@list Z)) (rest: (@list Z)) (out_addr: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : (j <= (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (j ÷ 2 ))) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((2 * values_size_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (2 * values_size_pre )) ”
) \/
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (out_size: Z) (j: Z) (done: (@list Z)) (rest: (@list Z)) (out_addr: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : (j <= (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (j ÷ 2 ))) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((2 * values_size_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (2 * values_size_pre )) ”
).

Definition p022_filter_integers_safety_wit_10_split_goal_1 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (out_size: Z) (j: Z) (done: (@list Z)) (rest: (@list Z)) (out_addr: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : (j <= (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (j ÷ 2 ))) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((2 * values_size_pre ) <= INT_MAX) ”
.

Definition p022_filter_integers_safety_wit_10_split_goal_2 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (out_size: Z) (j: Z) (done: (@list Z)) (rest: (@list Z)) (out_addr: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : (j <= (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (j ÷ 2 ))) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((INT_MIN) <= (2 * values_size_pre )) ”
.

Definition p022_filter_integers_safety_wit_11 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l: (@list Z)) (out_size: Z) (j: Z) (done: (@list Z)) (rest: (@list Z)) (out_addr: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : (j <= (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (j ÷ 2 ))) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p022_filter_integers_safety_wit_12 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (j ÷ 2 ))) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p022_filter_integers_safety_wit_13 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
) \/
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
).

Definition p022_filter_integers_safety_wit_13_split_goal_1 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((j + 1 ) <= INT_MAX) ”
.

Definition p022_filter_integers_safety_wit_13_split_goal_2 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p022_filter_integers_safety_wit_14 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p022_filter_integers_safety_wit_15 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full out_addr values_size_pre (replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l)) )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((return_size_pre) # Int  |->_)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p022_filter_integers_safety_wit_16 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full out_addr values_size_pre (replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l)) )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((return_size_pre) # Int  |->_)
|--
  “ ((j + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 2 )) ”
) \/
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full out_addr values_size_pre (replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l)) )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((return_size_pre) # Int  |->_)
|--
  “ ((j + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 2 )) ”
).

Definition p022_filter_integers_safety_wit_16_split_goal_1 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full out_addr values_size_pre (replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l)) )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((return_size_pre) # Int  |->_)
|--
  “ ((j + 2 ) <= INT_MAX) ”
.

Definition p022_filter_integers_safety_wit_16_split_goal_2 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full out_addr values_size_pre (replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l)) )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((return_size_pre) # Int  |->_)
|--
  “ ((INT_MIN) <= (j + 2 )) ”
.

Definition p022_filter_integers_safety_wit_17 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full out_addr values_size_pre (replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l)) )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((return_size_pre) # Int  |->_)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p022_filter_integers_safety_wit_18 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) <> 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done) (rest)))) (PreH4 : ((Zlength (done)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((j + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 2 )) ”
) \/
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) <> 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done) (rest)))) (PreH4 : ((Zlength (done)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((j + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 2 )) ”
).

Definition p022_filter_integers_safety_wit_18_split_goal_1 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) <> 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done) (rest)))) (PreH4 : ((Zlength (done)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((j + 2 ) <= INT_MAX) ”
.

Definition p022_filter_integers_safety_wit_18_split_goal_2 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) <> 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done) (rest)))) (PreH4 : ((Zlength (done)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ ((INT_MIN) <= (j + 2 )) ”
.

Definition p022_filter_integers_safety_wit_19 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) <> 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done) (rest)))) (PreH4 : ((Zlength (done)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p022_filter_integers_entail_wit_1 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l_2: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= values_size_pre)) (PreH3 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH4 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH5 : (EncodedPyValues flat )) ,
  (IntArray.full retval values_size_pre out_l_2 )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  EX (out_l: (@list Z))  (done: (@list Z))  (rest: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (2 * values_size_pre )) ” 
  &&  “ ((0 % ( 2 ) ) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (0 ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (0) (out_l)) ) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full retval values_size_pre out_l )
) \/
(
forall (values_size_pre: Z) (flat: (@list Z)) (out_l_2: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= values_size_pre)) (PreH3 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH4 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH5 : (EncodedPyValues flat )) ,
  TT && emp 
|--
  EX (done: (@list Z))  (rest: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (2 * values_size_pre )) ” 
  &&  “ ((0 % ( 2 ) ) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (0 ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l_2)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (0) (out_l_2)) ) ”
  &&  emp
).

Definition p022_filter_integers_entail_wit_2 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (done_2: (@list Z)) (rest_2: (@list Z)) (out_addr: Z) (PreH1 : (j < (2 * values_size_pre ))) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done_2) (rest_2)))) (PreH4 : ((Zlength (done_2)) = j)) (PreH5 : (0 <= j)) (PreH6 : (j <= (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l_2)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done_2 (sublist (0) (out_size) (out_l_2)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l_2 )
|--
  EX (out_l: (@list Z))  (done: (@list Z))  (rest: (@list Z)) ,
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ ((j + 1 ) < (2 * values_size_pre )) ” 
  &&  “ ((j % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (j ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) ) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
) \/
(
forall (values_size_pre: Z) (flat: (@list Z)) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (done_2: (@list Z)) (rest_2: (@list Z)) (out_addr: Z) (PreH1 : (j < (2 * values_size_pre ))) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done_2) (rest_2)))) (PreH4 : ((Zlength (done_2)) = j)) (PreH5 : (0 <= j)) (PreH6 : (j <= (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l_2)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done_2 (sublist (0) (out_size) (out_l_2)) )) ,
  TT && emp 
|--
  EX (done: (@list Z))  (rest: (@list Z)) ,
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ ((j + 1 ) < (2 * values_size_pre )) ” 
  &&  “ ((j % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (j ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l_2)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l_2)) ) ”
  &&  emp
).

Definition p022_filter_integers_entail_wit_3 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done_2: (@list Z)) (rest_2: (@list Z)) (out_l_2: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) = 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done_2) (rest_2)))) (PreH4 : ((Zlength (done_2)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l_2)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done_2 (sublist (0) (out_size) (out_l_2)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l_2 )
|--
  EX (out_l: (@list Z))  (done: (@list Z))  (rest: (@list Z)) ,
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ ((j + 1 ) < (2 * values_size_pre )) ” 
  &&  “ ((j % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < values_size_pre) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) ) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
) \/
(
forall (values_size_pre: Z) (flat: (@list Z)) (out_addr: Z) (done_2: (@list Z)) (rest_2: (@list Z)) (out_l_2: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) = 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done_2) (rest_2)))) (PreH4 : ((Zlength (done_2)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l_2)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done_2 (sublist (0) (out_size) (out_l_2)) )) ,
  TT && emp 
|--
  EX (done: (@list Z))  (rest: (@list Z)) ,
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ ((j + 1 ) < (2 * values_size_pre )) ” 
  &&  “ ((j % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < values_size_pre) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l_2)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l_2)) ) ”
  &&  emp
).

Definition p022_filter_integers_entail_wit_4_1 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done_2: (@list Z)) (rest_2: (@list Z)) (out_l_2: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done_2) (rest_2)))) (PreH3 : ((Zlength (done_2)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l_2)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done_2 (sublist (0) (out_size) (out_l_2)) )) ,
  (IntArray.full out_addr values_size_pre (replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l_2)) )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
|--
  EX (out_l: (@list Z))  (done: (@list Z))  (rest: (@list Z)) ,
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = (j + 2 )) ” 
  &&  “ (0 <= (j + 2 )) ” 
  &&  “ ((j + 2 ) <= (2 * values_size_pre )) ” 
  &&  “ (((j + 2 ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= ((j + 2 ) ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) ((out_size + 1 )) (out_l)) ) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
) \/
(
forall (values_size_pre: Z) (flat: (@list Z)) (out_addr: Z) (done_2: (@list Z)) (rest_2: (@list Z)) (out_l_2: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done_2) (rest_2)))) (PreH3 : ((Zlength (done_2)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l_2)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done_2 (sublist (0) (out_size) (out_l_2)) )) ,
  TT && emp 
|--
  EX (done: (@list Z))  (rest: (@list Z)) ,
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = (j + 2 )) ” 
  &&  “ (0 <= (j + 2 )) ” 
  &&  “ ((j + 2 ) <= (2 * values_size_pre )) ” 
  &&  “ (((j + 2 ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= ((j + 2 ) ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength ((replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l_2)))) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) ((out_size + 1 )) ((replace_Znth (out_size) ((Znth (j + 1 ) flat 0)) (out_l_2)))) ) ”
  &&  emp
).

Definition p022_filter_integers_entail_wit_4_2 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done_2: (@list Z)) (rest_2: (@list Z)) (out_l_2: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) <> 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done_2) (rest_2)))) (PreH4 : ((Zlength (done_2)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l_2)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done_2 (sublist (0) (out_size) (out_l_2)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l_2 )
|--
  EX (out_l: (@list Z))  (done: (@list Z))  (rest: (@list Z)) ,
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = (j + 2 )) ” 
  &&  “ (0 <= (j + 2 )) ” 
  &&  “ ((j + 2 ) <= (2 * values_size_pre )) ” 
  &&  “ (((j + 2 ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((j + 2 ) ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) ) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
) \/
(
forall (values_size_pre: Z) (flat: (@list Z)) (out_addr: Z) (done_2: (@list Z)) (rest_2: (@list Z)) (out_l_2: (@list Z)) (j: Z) (out_size: Z) (PreH1 : ((Znth j flat 0) <> 0)) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done_2) (rest_2)))) (PreH4 : ((Zlength (done_2)) = j)) (PreH5 : (0 <= j)) (PreH6 : ((j + 1 ) < (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l_2)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done_2 (sublist (0) (out_size) (out_l_2)) )) ,
  TT && emp 
|--
  EX (done: (@list Z))  (rest: (@list Z)) ,
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = (j + 2 )) ” 
  &&  “ (0 <= (j + 2 )) ” 
  &&  “ ((j + 2 ) <= (2 * values_size_pre )) ” 
  &&  “ (((j + 2 ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((j + 2 ) ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l_2)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l_2)) ) ”
  &&  emp
).

Definition p022_filter_integers_return_wit_1 := 
(
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (done: (@list Z)) (rest: (@list Z)) (out_addr: Z) (PreH1 : (j >= (2 * values_size_pre ))) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done) (rest)))) (PreH4 : ((Zlength (done)) = j)) (PreH5 : (0 <= j)) (PreH6 : (j <= (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l_2)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l_2)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> out_size)
  **  (IntArray.full out_addr values_size_pre out_l_2 )
|--
  EX (return_size_pre_v: Z)  (out_l: (@list Z)) ,
  “ (FilterIntegersFlat flat out_l ) ” 
  &&  “ (return_size_pre_v = (Zlength (out_l))) ” 
  &&  “ (0 <= return_size_pre_v) ” 
  &&  “ (return_size_pre_v <= values_size_pre) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> return_size_pre_v)
  **  (IntArray.full out_addr return_size_pre_v out_l )
) \/
(
forall (values_size_pre: Z) (flat: (@list Z)) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (done: (@list Z)) (rest: (@list Z)) (out_addr: Z) (PreH1 : (j >= (2 * values_size_pre ))) (PreH2 : (out_addr <> 0)) (PreH3 : (flat = (app (done) (rest)))) (PreH4 : ((Zlength (done)) = j)) (PreH5 : (0 <= j)) (PreH6 : (j <= (2 * values_size_pre ))) (PreH7 : ((j % ( 2 ) ) = 0)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (j ÷ 2 ))) (PreH10 : (EncodedPyValues flat )) (PreH11 : ((Zlength (out_l_2)) = values_size_pre)) (PreH12 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l_2)) )) ,
  (IntArray.full out_addr values_size_pre out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (out_size = (Zlength (out_l))) ” 
  &&  “ (out_size = (Zlength (out_l))) ” 
  &&  “ (FilterIntegersFlat flat out_l ) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= values_size_pre) ”
  &&  (IntArray.full out_addr (Zlength (out_l)) out_l )
).

Definition p022_filter_integers_return_wit_2 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (0 <= values_size_pre)) (PreH4 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH5 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH6 : (EncodedPyValues flat )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  (EX (return_size_pre_v: Z)  (out_l: (@list Z)) ,
  “ (FilterIntegersFlat flat out_l ) ” 
  &&  “ (return_size_pre_v = (Zlength (out_l))) ” 
  &&  “ (0 <= return_size_pre_v) ” 
  &&  “ (return_size_pre_v <= values_size_pre) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> return_size_pre_v)
  **  (IntArray.full 0 return_size_pre_v out_l ))
  ||
  (EX (return_size_pre_v_2: Z) ,
  “ (return_size_pre_v_2 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> return_size_pre_v_2))
.

Definition p022_filter_integers_return_wit_3 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_l_2: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= values_size_pre)) (PreH3 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH4 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH5 : (EncodedPyValues flat )) ,
  (IntArray.full retval values_size_pre out_l_2 )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> 0)
|--
  (EX (return_size_pre_v: Z)  (out_l: (@list Z)) ,
  “ (FilterIntegersFlat flat out_l ) ” 
  &&  “ (return_size_pre_v = (Zlength (out_l))) ” 
  &&  “ (0 <= return_size_pre_v) ” 
  &&  “ (return_size_pre_v <= values_size_pre) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> return_size_pre_v)
  **  (IntArray.full 0 return_size_pre_v out_l ))
  ||
  (EX (return_size_pre_v_2: Z) ,
  “ (return_size_pre_v_2 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |-> return_size_pre_v_2))
.

Definition p022_filter_integers_partial_solve_wit_1_pure := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (PreH1 : (0 <= values_size_pre)) (PreH2 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH3 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH4 : (EncodedPyValues flat )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "return_size" ) )) # Ptr  |-> return_size_pre)
  **  ((( &( "values_size" ) )) # Int  |-> values_size_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
|--
  “ (0 <= values_size_pre) ” 
  &&  “ (values_size_pre <= (INT_MAX ÷ 4 )) ” 
  &&  “ ((values_size_pre * sizeof(INT) ) = (values_size_pre * sizeof(INT) )) ”
.

Definition p022_filter_integers_partial_solve_wit_1_aux := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (PreH1 : (0 <= values_size_pre)) (PreH2 : (values_size_pre <= (INT_MAX ÷ 4 ))) (PreH3 : ((Zlength (flat)) = (2 * values_size_pre ))) (PreH4 : (EncodedPyValues flat )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
|--
  “ (0 <= values_size_pre) ” 
  &&  “ (values_size_pre <= (INT_MAX ÷ 4 )) ” 
  &&  “ ((values_size_pre * sizeof(INT) ) = (values_size_pre * sizeof(INT) )) ” 
  &&  “ (0 <= values_size_pre) ” 
  &&  “ (values_size_pre <= (INT_MAX ÷ 4 )) ” 
  &&  “ ((Zlength (flat)) = (2 * values_size_pre )) ” 
  &&  “ (EncodedPyValues flat ) ”
  &&  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
.

Definition p022_filter_integers_partial_solve_wit_1 := p022_filter_integers_partial_solve_wit_1_pure -> p022_filter_integers_partial_solve_wit_1_aux.

Definition p022_filter_integers_partial_solve_wit_2 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (j ÷ 2 ))) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ ((j + 1 ) < (2 * values_size_pre )) ” 
  &&  “ ((j % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (j ÷ 2 )) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) ) ”
  &&  (((values_pre + (j * sizeof(INT)))) # Int  |-> (Znth j flat 0))
  **  (IntArray.missing_i values_pre j 0 (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
.

Definition p022_filter_integers_partial_solve_wit_3 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ ((j + 1 ) < (2 * values_size_pre )) ” 
  &&  “ ((j % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < values_size_pre) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) ) ”
  &&  (((values_pre + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) flat 0))
  **  (IntArray.missing_i values_pre (j + 1 ) 0 (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
.

Definition p022_filter_integers_partial_solve_wit_4 := 
forall (return_size_pre: Z) (values_size_pre: Z) (values_pre: Z) (flat: (@list Z)) (out_addr: Z) (done: (@list Z)) (rest: (@list Z)) (out_l: (@list Z)) (j: Z) (out_size: Z) (PreH1 : (out_addr <> 0)) (PreH2 : (flat = (app (done) (rest)))) (PreH3 : ((Zlength (done)) = j)) (PreH4 : (0 <= j)) (PreH5 : ((j + 1 ) < (2 * values_size_pre ))) (PreH6 : ((j % ( 2 ) ) = 0)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size < values_size_pre)) (PreH9 : (EncodedPyValues flat )) (PreH10 : ((Zlength (out_l)) = values_size_pre)) (PreH11 : (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) )) ,
  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
  **  (IntArray.full out_addr values_size_pre out_l )
|--
  “ (out_addr <> 0) ” 
  &&  “ (flat = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ ((j + 1 ) < (2 * values_size_pre )) ” 
  &&  “ ((j % ( 2 ) ) = 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < values_size_pre) ” 
  &&  “ (EncodedPyValues flat ) ” 
  &&  “ ((Zlength (out_l)) = values_size_pre) ” 
  &&  “ (FilterIntegersFlat done (sublist (0) (out_size) (out_l)) ) ”
  &&  (((out_addr + (out_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i out_addr out_size 0 values_size_pre out_l )
  **  (IntArray.full values_pre (2 * values_size_pre ) flat )
  **  ((return_size_pre) # Int  |->_)
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p022_filter_integers_safety_wit_1 : p022_filter_integers_safety_wit_1.
Axiom proof_of_p022_filter_integers_safety_wit_2 : p022_filter_integers_safety_wit_2.
Axiom proof_of_p022_filter_integers_safety_wit_3 : p022_filter_integers_safety_wit_3.
Axiom proof_of_p022_filter_integers_safety_wit_4 : p022_filter_integers_safety_wit_4.
Axiom proof_of_p022_filter_integers_safety_wit_5 : p022_filter_integers_safety_wit_5.
Axiom proof_of_p022_filter_integers_safety_wit_6 : p022_filter_integers_safety_wit_6.
Axiom proof_of_p022_filter_integers_safety_wit_7 : p022_filter_integers_safety_wit_7.
Axiom proof_of_p022_filter_integers_safety_wit_8 : p022_filter_integers_safety_wit_8.
Axiom proof_of_p022_filter_integers_safety_wit_9 : p022_filter_integers_safety_wit_9.
Axiom proof_of_p022_filter_integers_safety_wit_10 : p022_filter_integers_safety_wit_10.
Axiom proof_of_p022_filter_integers_safety_wit_11 : p022_filter_integers_safety_wit_11.
Axiom proof_of_p022_filter_integers_safety_wit_12 : p022_filter_integers_safety_wit_12.
Axiom proof_of_p022_filter_integers_safety_wit_13 : p022_filter_integers_safety_wit_13.
Axiom proof_of_p022_filter_integers_safety_wit_14 : p022_filter_integers_safety_wit_14.
Axiom proof_of_p022_filter_integers_safety_wit_15 : p022_filter_integers_safety_wit_15.
Axiom proof_of_p022_filter_integers_safety_wit_16 : p022_filter_integers_safety_wit_16.
Axiom proof_of_p022_filter_integers_safety_wit_17 : p022_filter_integers_safety_wit_17.
Axiom proof_of_p022_filter_integers_safety_wit_18 : p022_filter_integers_safety_wit_18.
Axiom proof_of_p022_filter_integers_safety_wit_19 : p022_filter_integers_safety_wit_19.
Axiom proof_of_p022_filter_integers_entail_wit_1 : p022_filter_integers_entail_wit_1.
Axiom proof_of_p022_filter_integers_entail_wit_2 : p022_filter_integers_entail_wit_2.
Axiom proof_of_p022_filter_integers_entail_wit_3 : p022_filter_integers_entail_wit_3.
Axiom proof_of_p022_filter_integers_entail_wit_4_1 : p022_filter_integers_entail_wit_4_1.
Axiom proof_of_p022_filter_integers_entail_wit_4_2 : p022_filter_integers_entail_wit_4_2.
Axiom proof_of_p022_filter_integers_return_wit_1 : p022_filter_integers_return_wit_1.
Axiom proof_of_p022_filter_integers_return_wit_2 : p022_filter_integers_return_wit_2.
Axiom proof_of_p022_filter_integers_return_wit_3 : p022_filter_integers_return_wit_3.
Axiom proof_of_p022_filter_integers_partial_solve_wit_1_pure : p022_filter_integers_partial_solve_wit_1_pure.
Axiom proof_of_p022_filter_integers_partial_solve_wit_1 : p022_filter_integers_partial_solve_wit_1.
Axiom proof_of_p022_filter_integers_partial_solve_wit_2 : p022_filter_integers_partial_solve_wit_2.
Axiom proof_of_p022_filter_integers_partial_solve_wit_3 : p022_filter_integers_partial_solve_wit_3.
Axiom proof_of_p022_filter_integers_partial_solve_wit_4 : p022_filter_integers_partial_solve_wit_4.

End VC_Correct.
