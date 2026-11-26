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
Require Import p090_next_smallest.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function sort_int_array -----*)

Definition sort_int_array_safety_wit_1 := 
forall (ascending_pre: Z) (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) ,
  “ (array_pre <> 0) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (0 <= init_size_pre) ” 
  &&  “ (init_size_pre <= size_pre) ” 
  &&  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ascending" ) )) # Int  |-> ascending_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  (IntArray.seg array_pre 0 init_size_pre l )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_int_array_safety_wit_2 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (ascending: Z) (i: Z) (l0: (@list Z)) (l3: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < init_size_pre) ” 
  &&  “ (l = (app (l1) (l2))) ” 
  &&  “ (l3 = (app (l0) (l2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.seg array_pre 0 init_size_pre l3 )
  **  ((( &( "key" ) )) # Int  |-> (Znth (i - 0 ) l3 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition sort_int_array_safety_wit_3 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (ascending: Z) (i: Z) (l0: (@list Z)) (l3: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < init_size_pre) ” 
  &&  “ (l = (app (l1) (l2))) ” 
  &&  “ (l3 = (app (l0) (l2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.seg array_pre 0 init_size_pre l3 )
  **  ((( &( "key" ) )) # Int  |-> (Znth (i - 0 ) l3 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_int_array_safety_wit_4 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_int_array_safety_wit_5 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) > key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sort_int_array_safety_wit_6 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) > key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_int_array_safety_wit_7 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) > key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.full array_pre init_size_pre (replace_Znth ((j + 1 )) ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0)) ((app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)))) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_int_array_safety_wit_8 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ (j < 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sort_int_array_safety_wit_9 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) <= key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sort_int_array_safety_wit_10 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) <= key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_int_array_safety_wit_11 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ (j < 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_int_array_safety_wit_12 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ (j < 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.full array_pre init_size_pre (replace_Znth ((j + 1 )) (key) ((app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)))) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_int_array_safety_wit_13 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) <= key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.full array_pre init_size_pre (replace_Znth ((j + 1 )) (key) ((app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)))) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "init_size" ) )) # Int  |-> init_size_pre)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ascending" ) )) # Int  |-> ascending)
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_int_array_entail_wit_1 := 
forall (ascending_pre: Z) (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) ,
  “ (array_pre <> 0) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (0 <= init_size_pre) ” 
  &&  “ (init_size_pre <= size_pre) ” 
  &&  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ”
  &&  (IntArray.seg array_pre 0 init_size_pre l )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  EX (l0: (@list Z))  (l3: (@list Z))  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = (app (l1) (l2))) ” 
  &&  “ (l3 = (app (l0) (l2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (1 = (Zlength (l1))) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending_pre l0 ) ”
  &&  (IntArray.seg array_pre 0 init_size_pre l3 )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_entail_wit_2 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (ascending: Z) (i: Z) (l0_2: (@list Z)) (l3: (@list Z)) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ (i < init_size_pre) ” 
  &&  “ (l = (app (l1_2) (l2_2))) ” 
  &&  “ (l3 = (app (l0_2) (l2_2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= init_size_pre) ” 
  &&  “ (Permutation l1_2 l0_2 ) ” 
  &&  “ (sorted_int_list_by ascending l0_2 ) ”
  &&  (IntArray.seg array_pre 0 init_size_pre l3 )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  EX (l2: (@list Z))  (l3_2: (@list Z))  (l0: (@list Z))  (l1: (@list Z))  (l4: (@list Z)) ,
  “ (l = (app (l1) ((cons ((Znth (i - 0 ) l3 0)) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3_2))) ” 
  &&  “ (0 <= ((i - 1 ) + 1 )) ” 
  &&  “ (((i - 1 ) + 1 ) = (Zlength (l2))) ” 
  &&  “ (((i - 1 ) + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth (((i - 1 ) + 1 )) (l0) ((Znth (i - 0 ) l3 0)))) (l3_2))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_entail_wit_3 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2_2: (@list Z)) (l3_2: (@list Z)) (ascending: Z) (l0_2: (@list Z)) (i: Z) (l1_2: (@list Z)) (key: Z) (l4_2: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2_2) ((cons ((Znth ((j + 1 )) (l0_2) (key))) (l3_2))))) (l4_2)) 0) > key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1_2) ((cons (key) (l4_2))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1_2 l0_2 ) ” 
  &&  “ (sorted_int_list_by ascending l0_2 ) ” 
  &&  “ (l0_2 = (app (l2_2) (l3_2))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2_2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.full array_pre init_size_pre (replace_Znth ((j + 1 )) ((Znth (j - 0 ) (app ((app (l2_2) ((cons ((Znth ((j + 1 )) (l0_2) (key))) (l3_2))))) (l4_2)) 0)) ((app ((app (l2_2) ((cons ((Znth ((j + 1 )) (l0_2) (key))) (l3_2))))) (l4_2)))) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  EX (l2: (@list Z))  (l3: (@list Z))  (l0: (@list Z))  (l1: (@list Z))  (l4: (@list Z)) ,
  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= ((j - 1 ) + 1 )) ” 
  &&  “ (((j - 1 ) + 1 ) = (Zlength (l2))) ” 
  &&  “ (((j - 1 ) + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth (((j - 1 ) + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_entail_wit_4_1 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2_2: (@list Z)) (l3_2: (@list Z)) (ascending: Z) (l0_2: (@list Z)) (i: Z) (l1_2: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2_2) ((cons ((Znth ((j + 1 )) (l0_2) (key))) (l3_2))))) (l4)) 0) <= key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1_2) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1_2 l0_2 ) ” 
  &&  “ (sorted_int_list_by ascending l0_2 ) ” 
  &&  “ (l0_2 = (app (l2_2) (l3_2))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2_2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.full array_pre init_size_pre (replace_Znth ((j + 1 )) (key) ((app ((app (l2_2) ((cons ((Znth ((j + 1 )) (l0_2) (key))) (l3_2))))) (l4)))) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  EX (l0: (@list Z))  (l3: (@list Z))  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = (app (l1) (l2))) ” 
  &&  “ (l3 = (app (l0) (l2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ”
  &&  (IntArray.seg array_pre 0 init_size_pre l3 )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_entail_wit_4_2 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2_2: (@list Z)) (l3_2: (@list Z)) (ascending: Z) (l0_2: (@list Z)) (i: Z) (l1_2: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ (j < 0) ” 
  &&  “ (l = (app (l1_2) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1_2 l0_2 ) ” 
  &&  “ (sorted_int_list_by ascending l0_2 ) ” 
  &&  “ (l0_2 = (app (l2_2) (l3_2))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2_2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.full array_pre init_size_pre (replace_Znth ((j + 1 )) (key) ((app ((app (l2_2) ((cons ((Znth ((j + 1 )) (l0_2) (key))) (l3_2))))) (l4)))) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  EX (l0: (@list Z))  (l3: (@list Z))  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = (app (l1) (l2))) ” 
  &&  “ (l3 = (app (l0) (l2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ”
  &&  (IntArray.seg array_pre 0 init_size_pre l3 )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_return_wit_1 := 
forall (ascending_pre: Z) (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (ascending: Z) (i: Z) (l0: (@list Z)) (l3: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i >= init_size_pre) ” 
  &&  “ (l = (app (l1) (l2))) ” 
  &&  “ (l3 = (app (l0) (l2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ”
  &&  (IntArray.seg array_pre 0 init_size_pre l3 )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (init_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (init_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by ascending_pre sorted_l ) ” 
  &&  “ (Permutation l sorted_l ) ”
  &&  (IntArray.full array_pre size_pre sorted_full_l )
.

Definition sort_int_array_partial_solve_wit_1 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (ascending: Z) (i: Z) (l0: (@list Z)) (l3: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < init_size_pre) ” 
  &&  “ (l = (app (l1) (l2))) ” 
  &&  “ (l3 = (app (l0) (l2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ”
  &&  (IntArray.seg array_pre 0 init_size_pre l3 )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (i < init_size_pre) ” 
  &&  “ (l = (app (l1) (l2))) ” 
  &&  “ (l3 = (app (l0) (l2))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ”
  &&  (((array_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth (i - 0 ) l3 0))
  **  (IntArray.missing_i array_pre i 0 init_size_pre l3 )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_partial_solve_wit_2 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (((array_pre + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0))
  **  (IntArray.missing_i array_pre j 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_partial_solve_wit_3 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) > key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) > key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (((array_pre + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0))
  **  (IntArray.missing_i array_pre j 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_partial_solve_wit_4 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) > key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) > key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (((array_pre + ((j + 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i array_pre (j + 1 ) 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_partial_solve_wit_5 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) <= key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ ((Znth (j - 0 ) (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0) <= key) ” 
  &&  “ (j >= 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (((array_pre + ((j + 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i array_pre (j + 1 ) 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

Definition sort_int_array_partial_solve_wit_6 := 
forall (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l: (@list Z)) (j: Z) (l2: (@list Z)) (l3: (@list Z)) (ascending: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (key: Z) (l4: (@list Z)) ,
  “ (j < 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (IntArray.seg array_pre 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
|--
  “ (j < 0) ” 
  &&  “ (l = (app (l1) ((cons (key) (l4))))) ” 
  &&  “ (init_size_pre = (Zlength (l))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < init_size_pre) ” 
  &&  “ (Permutation l1 l0 ) ” 
  &&  “ (sorted_int_list_by ascending l0 ) ” 
  &&  “ (l0 = (app (l2) (l3))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) = (Zlength (l2))) ” 
  &&  “ ((j + 1 ) <= i) ”
  &&  (((array_pre + ((j + 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i array_pre (j + 1 ) 0 init_size_pre (app ((app (l2) ((cons ((Znth ((j + 1 )) (l0) (key))) (l3))))) (l4)) )
  **  (IntArray.undef_seg array_pre init_size_pre size_pre )
.

(*----- Function p090_next_smallest -----*)

Definition p090_next_smallest_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p090_next_smallest_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_4 := 
forall (input_l: (@list Z)) (lst: Z) (lst_size: Z) ,
  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  (IntArray.seg lst 0 lst_size input_l )
  **  (IntArray.undef_seg lst lst_size lst_size )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_5 := 
forall (input_l: (@list Z)) (lst: Z) (lst_size: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) ,
  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (lst_size = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full lst lst_size sorted_full_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_6 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p090_next_smallest_safety_wit_7 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_8 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ ((Znth i sorted_l 0) = (Znth (i - 1 ) sorted_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p090_next_smallest_safety_wit_9 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (i >= lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size sorted_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p090_next_smallest_safety_wit_10 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (i >= lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size sorted_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (lst_size_pre > 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_pre <> 0) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
  &&  (IntArray.seg lst_pre 0 lst_size_pre input_l )
  **  (IntArray.undef_seg lst_pre lst_size_pre lst_size_pre )
.

Definition p090_next_smallest_entail_wit_2 := 
forall (input_l: (@list Z)) (lst: Z) (lst_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) ,
  “ (lst_size = (Zlength (sorted_l_2))) ” 
  &&  “ (lst_size = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size) (sorted_full_l)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  (IntArray.full lst lst_size sorted_full_l )
|--
  EX (sorted_l: (@list Z)) ,
  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= lst_size) ” 
  &&  “ (no_distinct_prefix 1 sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
.

Definition p090_next_smallest_entail_wit_3 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l_2: (@list Z)) (lst_size: Z) ,
  “ ((Znth i sorted_l_2 0) = (Znth (i - 1 ) sorted_l_2 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l_2))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l_2 ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ”
  &&  (IntArray.full lst lst_size sorted_l_2 )
|--
  EX (sorted_l: (@list Z)) ,
  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size) ” 
  &&  “ (no_distinct_prefix (i + 1 ) sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
.

Definition p090_next_smallest_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (i >= lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  EX (final_l: (@list Z)) ,
  “ (problem_90_spec input_l (-1) ) ” 
  &&  “ (lst_size_pre = (Zlength (final_l))) ”
  &&  (IntArray.full lst_pre lst_size_pre final_l )
.

Definition p090_next_smallest_return_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ ((Znth i sorted_l 0) <> (Znth (i - 1 ) sorted_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  EX (final_l: (@list Z)) ,
  “ (problem_90_spec input_l (Znth i sorted_l 0) ) ” 
  &&  “ (lst_size_pre = (Zlength (final_l))) ”
  &&  (IntArray.full lst_pre lst_size_pre final_l )
.

Definition p090_next_smallest_return_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  EX (final_l: (@list Z)) ,
  “ (problem_90_spec input_l (-1) ) ” 
  &&  “ (lst_size_pre = (Zlength (final_l))) ”
  &&  (IntArray.full lst_pre lst_size_pre final_l )
.

Definition p090_next_smallest_partial_solve_wit_1_pure := 
forall (input_l: (@list Z)) (lst: Z) (lst_size: Z) ,
  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  (IntArray.seg lst 0 lst_size input_l )
  **  (IntArray.undef_seg lst lst_size lst_size )
|--
  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
.

Definition p090_next_smallest_partial_solve_wit_1_aux := 
forall (input_l: (@list Z)) (lst: Z) (lst_size: Z) ,
  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  (IntArray.seg lst 0 lst_size input_l )
  **  (IntArray.undef_seg lst lst_size lst_size )
|--
  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  (IntArray.seg lst 0 lst_size input_l )
  **  (IntArray.undef_seg lst lst_size lst_size )
.

Definition p090_next_smallest_partial_solve_wit_1 := p090_next_smallest_partial_solve_wit_1_pure -> p090_next_smallest_partial_solve_wit_1_aux.

Definition p090_next_smallest_partial_solve_wit_2 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (((lst + (i * sizeof(INT) ) )) # Int  |-> (Znth i sorted_l 0))
  **  (IntArray.missing_i lst i 0 lst_size sorted_l )
.

Definition p090_next_smallest_partial_solve_wit_3 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (((lst + ((i - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (i - 1 ) sorted_l 0))
  **  (IntArray.missing_i lst (i - 1 ) 0 lst_size sorted_l )
.

Definition p090_next_smallest_partial_solve_wit_4 := 
forall (input_l: (@list Z)) (lst: Z) (i: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ ((Znth i sorted_l 0) <> (Znth (i - 1 ) sorted_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  “ ((Znth i sorted_l 0) <> (Znth (i - 1 ) sorted_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (((lst + (i * sizeof(INT) ) )) # Int  |-> (Znth i sorted_l 0))
  **  (IntArray.missing_i lst i 0 lst_size sorted_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_sort_int_array_safety_wit_1 : sort_int_array_safety_wit_1.
Axiom proof_of_sort_int_array_safety_wit_2 : sort_int_array_safety_wit_2.
Axiom proof_of_sort_int_array_safety_wit_3 : sort_int_array_safety_wit_3.
Axiom proof_of_sort_int_array_safety_wit_4 : sort_int_array_safety_wit_4.
Axiom proof_of_sort_int_array_safety_wit_5 : sort_int_array_safety_wit_5.
Axiom proof_of_sort_int_array_safety_wit_6 : sort_int_array_safety_wit_6.
Axiom proof_of_sort_int_array_safety_wit_7 : sort_int_array_safety_wit_7.
Axiom proof_of_sort_int_array_safety_wit_8 : sort_int_array_safety_wit_8.
Axiom proof_of_sort_int_array_safety_wit_9 : sort_int_array_safety_wit_9.
Axiom proof_of_sort_int_array_safety_wit_10 : sort_int_array_safety_wit_10.
Axiom proof_of_sort_int_array_safety_wit_11 : sort_int_array_safety_wit_11.
Axiom proof_of_sort_int_array_safety_wit_12 : sort_int_array_safety_wit_12.
Axiom proof_of_sort_int_array_safety_wit_13 : sort_int_array_safety_wit_13.
Axiom proof_of_sort_int_array_entail_wit_1 : sort_int_array_entail_wit_1.
Axiom proof_of_sort_int_array_entail_wit_2 : sort_int_array_entail_wit_2.
Axiom proof_of_sort_int_array_entail_wit_3 : sort_int_array_entail_wit_3.
Axiom proof_of_sort_int_array_entail_wit_4_1 : sort_int_array_entail_wit_4_1.
Axiom proof_of_sort_int_array_entail_wit_4_2 : sort_int_array_entail_wit_4_2.
Axiom proof_of_sort_int_array_return_wit_1 : sort_int_array_return_wit_1.
Axiom proof_of_sort_int_array_partial_solve_wit_1 : sort_int_array_partial_solve_wit_1.
Axiom proof_of_sort_int_array_partial_solve_wit_2 : sort_int_array_partial_solve_wit_2.
Axiom proof_of_sort_int_array_partial_solve_wit_3 : sort_int_array_partial_solve_wit_3.
Axiom proof_of_sort_int_array_partial_solve_wit_4 : sort_int_array_partial_solve_wit_4.
Axiom proof_of_sort_int_array_partial_solve_wit_5 : sort_int_array_partial_solve_wit_5.
Axiom proof_of_sort_int_array_partial_solve_wit_6 : sort_int_array_partial_solve_wit_6.
Axiom proof_of_p090_next_smallest_safety_wit_1 : p090_next_smallest_safety_wit_1.
Axiom proof_of_p090_next_smallest_safety_wit_2 : p090_next_smallest_safety_wit_2.
Axiom proof_of_p090_next_smallest_safety_wit_3 : p090_next_smallest_safety_wit_3.
Axiom proof_of_p090_next_smallest_safety_wit_4 : p090_next_smallest_safety_wit_4.
Axiom proof_of_p090_next_smallest_safety_wit_5 : p090_next_smallest_safety_wit_5.
Axiom proof_of_p090_next_smallest_safety_wit_6 : p090_next_smallest_safety_wit_6.
Axiom proof_of_p090_next_smallest_safety_wit_7 : p090_next_smallest_safety_wit_7.
Axiom proof_of_p090_next_smallest_safety_wit_8 : p090_next_smallest_safety_wit_8.
Axiom proof_of_p090_next_smallest_safety_wit_9 : p090_next_smallest_safety_wit_9.
Axiom proof_of_p090_next_smallest_safety_wit_10 : p090_next_smallest_safety_wit_10.
Axiom proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Axiom proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Axiom proof_of_p090_next_smallest_entail_wit_3 : p090_next_smallest_entail_wit_3.
Axiom proof_of_p090_next_smallest_return_wit_1 : p090_next_smallest_return_wit_1.
Axiom proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Axiom proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Axiom proof_of_p090_next_smallest_partial_solve_wit_1_pure : p090_next_smallest_partial_solve_wit_1_pure.
Axiom proof_of_p090_next_smallest_partial_solve_wit_1 : p090_next_smallest_partial_solve_wit_1.
Axiom proof_of_p090_next_smallest_partial_solve_wit_2 : p090_next_smallest_partial_solve_wit_2.
Axiom proof_of_p090_next_smallest_partial_solve_wit_3 : p090_next_smallest_partial_solve_wit_3.
Axiom proof_of_p090_next_smallest_partial_solve_wit_4 : p090_next_smallest_partial_solve_wit_4.

End VC_Correct.
