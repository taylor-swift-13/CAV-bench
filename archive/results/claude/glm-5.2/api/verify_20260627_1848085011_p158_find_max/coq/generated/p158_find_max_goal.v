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
Require Import SimpleC.StdLib.string_lib.
Require Import p158_find_max.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function find_max -----*)

Definition find_max_safety_wit_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) ,
  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "unique" ) )) # Int  |->_)
  **  ((( &( "maxu" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "max" ) )) # Ptr  |->_)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "unique" ) )) # Int  |->_)
  **  ((( &( "maxu" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "unique" ) )) # Int  |->_)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_5 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_7 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_8 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_9 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_10 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_11 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_12 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (k <= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (best_idx = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : ((Zlength (seen_l)) = k)) (PreH16 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l) (0)) = 0))) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.seg ( &( "seen" ) ) 0 k seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l) (0)) = 0))) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.seg ( &( "seen" ) ) 0 k seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_14 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l) (0)) = 0))) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app (seen_l) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_15 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l) (0)) = 0))) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app (seen_l) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_16 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l) (0)) = 0))) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.seg ( &( "seen" ) ) 0 k seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cur: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (0 <= len)) (PreH15 : (0 <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= cur)) (PreH18 : (0 <= max)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_18 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (k <= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (0 <= cmp)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < words_size_pre)) (PreH19 : (0 <= j)) (PreH20 : (0 <= len)) (PreH21 : (0 <= ch)) (PreH22 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_19 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_20 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_21 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_22 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= row_ptr)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_23 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= row_ptr)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_24 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= row_ptr)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_25 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= j)) (PreH3 : (j < len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (ch < 128)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_26 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_27 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
).

Definition find_max_safety_wit_27_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((unique + 1 ) <= INT_MAX) ”
.

Definition find_max_safety_wit_27_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (unique + 1 )) ”
.

Definition find_max_safety_wit_28 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_29 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_30 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_31 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_32 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_33 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (unique = maxu)) (PreH12 : (i <> best_idx)) (PreH13 : (0 <= cmp)) (PreH14 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) cmp )) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr2)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_34 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (PreH1 : (cmp < 0)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (unique = maxu)) (PreH13 : (i <> best_idx)) (PreH14 : (0 <= cmp)) (PreH15 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) cmp )) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr2)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ False ”
.

Definition find_max_safety_wit_35 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= len)) (PreH21 : (0 <= ch)) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_36 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= len)) (PreH21 : (0 <= ch)) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_entail_wit_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Zlength (seen_l)) = 0) ” 
  &&  “ forall (c: Z) , (((0 <= c) /\ (c < 0)) -> ((Znth (c) (seen_l) (0)) = 0)) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 0 seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
|--
  “ ((Zlength ((@nil Z))) = 0) ”
  &&  emp
).

Definition find_max_entail_wit_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition find_max_entail_wit_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l_2)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l_2) (0)) = 0))) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app (seen_l_2) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ ((Zlength (seen_l)) = (k + 1 )) ” 
  &&  “ forall (c: Z) , (((0 <= c) /\ (c < (k + 1 ))) -> ((Znth (c) (seen_l) (0)) = 0)) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l_2)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l_2) (0)) = 0))) ,
  TT && emp 
|--
  “ (((Znth (0) ((app (seen_l_2) ((cons (0) ((@nil Z)))))) (0)) = 0) /\ ((Znth (((k + 1 ) - 1 )) ((app (seen_l_2) ((cons (0) ((@nil Z)))))) (0)) = 0)) ” 
  &&  “ ((Zlength ((app (seen_l_2) ((cons (0) ((@nil Z))))))) = (k + 1 )) ”
  &&  emp
).

Definition find_max_entail_wit_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l_2)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l_2) (0)) = 0))) ,
  TT && emp 
|--
  “ (((Znth (0) ((app (seen_l_2) ((cons (0) ((@nil Z)))))) (0)) = 0) /\ ((Znth (((k + 1 ) - 1 )) ((app (seen_l_2) ((cons (0) ((@nil Z)))))) (0)) = 0)) ”
.

Definition find_max_entail_wit_2_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l_2)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l_2) (0)) = 0))) ,
  TT && emp 
|--
  “ ((Zlength ((app (seen_l_2) ((cons (0) ((@nil Z))))))) = (k + 1 )) ”
.

Definition find_max_entail_wit_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l_2)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l_2) (0)) = 0))) ,
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (IntArray.seg ( &( "seen" ) ) 0 k seen_l_2 )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z))  (max: Z)  (cur: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= max) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (cmp <= INT_MAX)) (PreH2 : (cmp >= INT_MIN)) (PreH3 : (k >= 128)) (PreH4 : (0 <= k)) (PreH5 : (k <= 128)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (maxu = 0)) (PreH11 : (unique = 0)) (PreH12 : (cmp = 0)) (PreH13 : (best_idx = 0)) (PreH14 : (i = 0)) (PreH15 : (j = 0)) (PreH16 : (len = 0)) (PreH17 : (ch = 0)) (PreH18 : ((Zlength (seen_l_2)) = k)) (PreH19 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l_2) (0)) = 0))) ,
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (IntArray.seg ( &( "seen" ) ) 0 k seen_l_2 )
|--
  EX (seen_l: (@list Z))  (max: Z)  (cur: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= max) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
).

Definition find_max_entail_wit_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (max: Z) (cur: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (0 <= len)) (PreH15 : (0 <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= cur)) (PreH18 : (0 <= max)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z))  (cmp: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (max: Z) (cur: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (0 <= len)) (PreH15 : (0 <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= cur)) (PreH18 : (0 <= max)) ,
  TT && emp 
|--
  EX (cmp: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (reset_prefix_state_158 0 seen_l_2 ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp)
).

Definition find_max_entail_wit_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l_2)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
  &&  emp
).

Definition find_max_entail_wit_5_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
.

Definition find_max_entail_wit_6 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (seen_l = (zeros (128))) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (seen_l_2 = (zeros (128))) ”
  &&  emp
).

Definition find_max_entail_wit_6_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (seen_l_2 = (zeros (128))) ”
.

Definition find_max_entail_wit_7 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= len)) (PreH21 : (0 <= ch)) (PreH22 : (seen_l = (zeros (128)))) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (seen_l = (zeros (128)))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_7_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (seen_l = (zeros (128)))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_entail_wit_8 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= len)) (PreH21 : (0 <= ch)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition find_max_entail_wit_8_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_entail_wit_8_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_8_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition find_max_entail_wit_9 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= j) ” 
  &&  “ (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= row_ptr) ”
  &&  emp
).

Definition find_max_entail_wit_9_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= j)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_10 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= row_ptr)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l 0 ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= row_ptr)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ”
  &&  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_10_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= row_ptr)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ”
.

Definition find_max_entail_wit_10_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= row_ptr)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_10_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= row_ptr)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition find_max_entail_wit_10_split_goal_4 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= row_ptr)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_10_split_goal_5 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= row_ptr)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (0 <= len) ”
.

Definition find_max_entail_wit_10_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= row_ptr)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_entail_wit_11 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (row_ptr: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= (Znth j (Znth (i) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) < 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) < 128) ” 
  &&  “ (0 <= (Znth j (Znth (i) (rows) ((@nil Z))) 0)) ”
  &&  emp
).

Definition find_max_entail_wit_11_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) < 128) ”
.

Definition find_max_entail_wit_11_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (Znth (i) (rows) ((@nil Z))) 0)) ”
.

Definition find_max_entail_wit_12_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l_2)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l (unique + 1 ) ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition find_max_entail_wit_12_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ”
.

Definition find_max_entail_wit_12_1_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_12_1_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition find_max_entail_wit_12_1_split_goal_4 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_12_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l unique ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition find_max_entail_wit_12_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
.

Definition find_max_entail_wit_12_2_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_12_2_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition find_max_entail_wit_12_2_split_goal_4 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_13 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (row_ptr: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= j) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (row_ptr: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= row_ptr) ”
  &&  emp
).

Definition find_max_entail_wit_13_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_13_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (row_ptr: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_14 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (i <> best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= row_ptr)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z))  (row_ptr2: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (ch <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (ch >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (i <> best_idx)) (PreH11 : (unique = maxu)) (PreH12 : (unique <= maxu)) (PreH13 : (0 < words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (0 <= max)) (PreH21 : (0 <= row_ptr)) (PreH22 : (0 <= maxu)) (PreH23 : (maxu <= 128)) (PreH24 : (0 <= cmp)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < words_size_pre)) (PreH27 : (0 <= k)) (PreH28 : (k <= 128)) (PreH29 : (0 <= ch)) (PreH30 : (0 <= j)) (PreH31 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH32 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr2: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (CharArray.full row_ptr2 ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
).

Definition find_max_entail_wit_15 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (max: Z) (cmp: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (unique = maxu)) (PreH12 : (i <> best_idx)) (PreH13 : (0 <= max)) (PreH14 : (0 <= cmp)) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH17 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_entail_wit_16 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (i <> best_idx)) (PreH16 : (0 <= cmp)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH19 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (i <> best_idx)) (PreH16 : (0 <= cmp)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH19 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
|--
  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ” 
  &&  “ (0 <= retval) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
).

Definition find_max_entail_wit_16_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (i <> best_idx)) (PreH16 : (0 <= cmp)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH19 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
|--
  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ”
.

Definition find_max_entail_wit_16_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (i <> best_idx)) (PreH16 : (0 <= cmp)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH19 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
|--
  “ (0 <= retval) ”
.

Definition find_max_entail_wit_16_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (i <> best_idx)) (PreH16 : (0 <= cmp)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH19 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
|--
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
.

Definition find_max_entail_wit_17_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= row_ptr)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= row_ptr)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= cmp)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < words_size_pre)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= ch)) (PreH22 : (0 <= j)) (PreH23 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH24 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= len) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_17_1_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= row_ptr)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= cmp)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < words_size_pre)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= ch)) (PreH22 : (0 <= j)) (PreH23 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH24 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= len) ”
.

Definition find_max_entail_wit_17_1_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= row_ptr)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= cmp)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < words_size_pre)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= ch)) (PreH22 : (0 <= j)) (PreH23 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH24 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_17_1_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= row_ptr)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= cmp)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < words_size_pre)) (PreH19 : (0 <= k)) (PreH20 : (k <= 128)) (PreH21 : (0 <= ch)) (PreH22 : (0 <= j)) (PreH23 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH24 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_17_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= row_ptr)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH22 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= row_ptr)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= len) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_17_2_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= row_ptr)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= len) ”
.

Definition find_max_entail_wit_17_2_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= row_ptr)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= unique) ”
.

Definition find_max_entail_wit_17_2_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= row_ptr)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_17_2_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= row_ptr)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (0 <= j)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_17_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (PreH1 : (cmp >= 0)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (unique = maxu)) (PreH13 : (i <> best_idx)) (PreH14 : (0 <= cmp)) (PreH15 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) cmp )) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (len: Z)  (k: Z)  (j: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (0 <= row_ptr2) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (cmp >= 0)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (i <> best_idx)) (PreH16 : (0 <= cmp)) (PreH17 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) cmp )) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) ,
  (CharArray.full row_ptr2 ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
|--
  EX (ch: Z)  (len: Z)  (k: Z)  (j: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (0 <= row_ptr2) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_17_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= row_ptr)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= cmp)) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < words_size_pre)) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (0 <= ch)) (PreH19 : (0 <= j)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= row_ptr)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH22 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= len) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_17_4_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= row_ptr)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH22 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= len) ”
.

Definition find_max_entail_wit_17_4_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= row_ptr)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH22 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (unique <= 128) ”
.

Definition find_max_entail_wit_17_4_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= row_ptr)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH22 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (unique <= 128) ”
.

Definition find_max_entail_wit_17_4_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= row_ptr)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH22 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
.

Definition find_max_entail_wit_17_4_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= row_ptr)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (0 <= j)) (PreH21 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH22 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_18 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= len)) (PreH21 : (0 <= ch)) ,
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= max) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (cmp <= INT_MAX)) (PreH2 : (cmp >= INT_MIN)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (0 <= cmp)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < words_size_pre)) (PreH19 : (0 <= j)) (PreH20 : (0 <= k)) (PreH21 : (k <= 128)) (PreH22 : (0 <= len)) (PreH23 : (0 <= ch)) ,
  ((( &( "cmp" ) )) # Int  |-> cmp)
|--
  TT && emp 
).

Definition find_max_entail_wit_18_split_goal_emp := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (cmp <= INT_MAX)) (PreH2 : (cmp >= INT_MIN)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (0 <= cmp)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < words_size_pre)) (PreH19 : (0 <= j)) (PreH20 : (0 <= k)) (PreH21 : (k <= 128)) (PreH22 : (0 <= len)) (PreH23 : (0 <= ch)) ,
  ((( &( "cmp" ) )) # Int  |-> cmp)
|--
  TT && emp 
.

Definition find_max_entail_wit_19 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cur: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (0 <= len)) (PreH15 : (0 <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= cur)) (PreH18 : (0 <= max)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (cmp: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= unique) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cur: Z) (ch: Z) (j: Z) (len: Z) (unique: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (0 <= len)) (PreH15 : (0 <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= cur)) (PreH18 : (0 <= max)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  EX (cmp: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= unique) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
).

Definition find_max_entail_wit_20 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (cmp: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) (PreH10 : (0 <= cmp)) (PreH11 : (0 <= maxu)) (PreH12 : (0 <= i)) (PreH13 : (0 <= j)) (PreH14 : (0 <= k)) (PreH15 : (k <= 128)) (PreH16 : (0 <= len)) (PreH17 : (0 <= ch)) (PreH18 : (0 <= unique)) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
|--
  EX (row_ptr: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= unique) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (cmp: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : (0 <= cmp)) (PreH12 : (0 <= maxu)) (PreH13 : (0 <= i)) (PreH14 : (0 <= j)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (0 <= len)) (PreH18 : (0 <= ch)) (PreH19 : (0 <= unique)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
).

Definition find_max_entail_wit_20_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (cmp: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : (0 <= cmp)) (PreH12 : (0 <= maxu)) (PreH13 : (0 <= i)) (PreH14 : (0 <= j)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (0 <= len)) (PreH18 : (0 <= ch)) (PreH19 : (0 <= unique)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
.

Definition find_max_entail_wit_21 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (cmp: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) (PreH10 : (0 <= cmp)) (PreH11 : (0 <= maxu)) (PreH12 : (0 <= i)) (PreH13 : (0 <= j)) (PreH14 : (0 <= k)) (PreH15 : (k <= 128)) (PreH16 : (0 <= len)) (PreH17 : (0 <= ch)) (PreH18 : (0 <= unique)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
|--
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= unique) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
.

Definition find_max_return_wit_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (maxu: Z) (best_idx_2: Z) (cur: Z) (cmp: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (best_prefix_state_158 rows words_size_pre best_idx_2 maxu )) (PreH6 : (0 <= best_idx_2)) (PreH7 : (best_idx_2 < words_size_pre)) (PreH8 : (0 <= cur)) (PreH9 : (0 <= cmp)) (PreH10 : (0 <= maxu)) (PreH11 : (0 <= i)) (PreH12 : (0 <= j)) (PreH13 : (0 <= k)) (PreH14 : (k <= 128)) (PreH15 : (0 <= len)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= unique)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre best_idx_2 row_ptr_2 rows )
  **  (((words_pre + (best_idx_2 * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))) (Znth (best_idx_2) (rows) ((@nil Z))) )
|--
  EX (row_ptr: Z)  (best_idx: Z) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (row_ptr_2 = row_ptr) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (maxu: Z) (best_idx_2: Z) (cur: Z) (cmp: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx_2 maxu )) (PreH7 : (0 <= best_idx_2)) (PreH8 : (best_idx_2 < words_size_pre)) (PreH9 : (0 <= cur)) (PreH10 : (0 <= cmp)) (PreH11 : (0 <= maxu)) (PreH12 : (0 <= i)) (PreH13 : (0 <= j)) (PreH14 : (0 <= k)) (PreH15 : (k <= 128)) (PreH16 : (0 <= len)) (PreH17 : (0 <= ch)) (PreH18 : (0 <= unique)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre best_idx_2 row_ptr_2 rows )
  **  (((words_pre + (best_idx_2 * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))) (Znth (best_idx_2) (rows) ((@nil Z))) )
|--
  EX (best_idx: Z) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition find_max_partial_solve_wit_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) ,
  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth 0 rows __default__List_Z)))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ”
  &&  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
.

Definition find_max_partial_solve_wit_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : ((Zlength (seen_l)) = k)) (PreH17 : forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l) (0)) = 0))) ,
  (IntArray.seg ( &( "seen" ) ) 0 k seen_l )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (k < 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ ((Zlength (seen_l)) = k) ” 
  &&  “ forall (c: Z) , (((0 <= c) /\ (c < k)) -> ((Znth (c) (seen_l) (0)) = 0)) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (IntArray.seg ( &( "seen" ) ) 0 k seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (cmp: Z) (unique: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= cmp)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= j)) (PreH21 : (0 <= len)) (PreH22 : (0 <= ch)) (PreH23 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (k < 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) k 0 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_4_pure := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique)) (PreH12 : (unique <= 128)) (PreH13 : (0 <= cmp)) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < words_size_pre)) (PreH16 : (0 <= j)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= len)) (PreH20 : (0 <= ch)) (PreH21 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH22 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_4_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (unique: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique)) (PreH12 : (unique <= 128)) (PreH13 : (0 <= cmp)) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < words_size_pre)) (PreH16 : (0 <= j)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= len)) (PreH20 : (0 <= ch)) (PreH21 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH22 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
.

Definition find_max_partial_solve_wit_4 := find_max_partial_solve_wit_4_pure -> find_max_partial_solve_wit_4_aux.

Definition find_max_partial_solve_wit_5 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (row_ptr: Z) (ch: Z) (k: Z) (cmp: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= cmp)) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < words_size_pre)) (PreH17 : (0 <= k)) (PreH18 : (k <= 128)) (PreH19 : (0 <= ch)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH24 : (0 <= ch)) (PreH25 : (ch < 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (j < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= len) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((row_ptr + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (Znth (i) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr j 0 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= j)) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= cmp)) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < words_size_pre)) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |-> (Znth ch seen_l 0))
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_partial_solve_wit_7 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (j: Z) (len: Z) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= cmp)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= k)) (PreH19 : (k <= 128)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Znth ch seen_l 0) = 0) ” 
  &&  “ (0 <= (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_partial_solve_wit_8_pure := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (unique = maxu)) (PreH12 : (i <> best_idx)) (PreH13 : (0 <= cmp)) (PreH14 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr2)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_8_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr2: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cmp: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (unique = maxu)) (PreH12 : (i <> best_idx)) (PreH13 : (0 <= cmp)) (PreH14 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 <= cmp) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr2 (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx row_ptr2 rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr2)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_partial_solve_wit_8 := find_max_partial_solve_wit_8_pure -> find_max_partial_solve_wit_8_aux.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_find_max_safety_wit_1 : find_max_safety_wit_1.
Axiom proof_of_find_max_safety_wit_2 : find_max_safety_wit_2.
Axiom proof_of_find_max_safety_wit_3 : find_max_safety_wit_3.
Axiom proof_of_find_max_safety_wit_4 : find_max_safety_wit_4.
Axiom proof_of_find_max_safety_wit_5 : find_max_safety_wit_5.
Axiom proof_of_find_max_safety_wit_6 : find_max_safety_wit_6.
Axiom proof_of_find_max_safety_wit_7 : find_max_safety_wit_7.
Axiom proof_of_find_max_safety_wit_8 : find_max_safety_wit_8.
Axiom proof_of_find_max_safety_wit_9 : find_max_safety_wit_9.
Axiom proof_of_find_max_safety_wit_10 : find_max_safety_wit_10.
Axiom proof_of_find_max_safety_wit_11 : find_max_safety_wit_11.
Axiom proof_of_find_max_safety_wit_12 : find_max_safety_wit_12.
Axiom proof_of_find_max_safety_wit_13 : find_max_safety_wit_13.
Axiom proof_of_find_max_safety_wit_14 : find_max_safety_wit_14.
Axiom proof_of_find_max_safety_wit_15 : find_max_safety_wit_15.
Axiom proof_of_find_max_safety_wit_16 : find_max_safety_wit_16.
Axiom proof_of_find_max_safety_wit_17 : find_max_safety_wit_17.
Axiom proof_of_find_max_safety_wit_18 : find_max_safety_wit_18.
Axiom proof_of_find_max_safety_wit_19 : find_max_safety_wit_19.
Axiom proof_of_find_max_safety_wit_20 : find_max_safety_wit_20.
Axiom proof_of_find_max_safety_wit_21 : find_max_safety_wit_21.
Axiom proof_of_find_max_safety_wit_22 : find_max_safety_wit_22.
Axiom proof_of_find_max_safety_wit_23 : find_max_safety_wit_23.
Axiom proof_of_find_max_safety_wit_24 : find_max_safety_wit_24.
Axiom proof_of_find_max_safety_wit_25 : find_max_safety_wit_25.
Axiom proof_of_find_max_safety_wit_26 : find_max_safety_wit_26.
Axiom proof_of_find_max_safety_wit_27 : find_max_safety_wit_27.
Axiom proof_of_find_max_safety_wit_28 : find_max_safety_wit_28.
Axiom proof_of_find_max_safety_wit_29 : find_max_safety_wit_29.
Axiom proof_of_find_max_safety_wit_30 : find_max_safety_wit_30.
Axiom proof_of_find_max_safety_wit_31 : find_max_safety_wit_31.
Axiom proof_of_find_max_safety_wit_32 : find_max_safety_wit_32.
Axiom proof_of_find_max_safety_wit_33 : find_max_safety_wit_33.
Axiom proof_of_find_max_safety_wit_34 : find_max_safety_wit_34.
Axiom proof_of_find_max_safety_wit_35 : find_max_safety_wit_35.
Axiom proof_of_find_max_safety_wit_36 : find_max_safety_wit_36.
Axiom proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Axiom proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Axiom proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Axiom proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Axiom proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Axiom proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Axiom proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Axiom proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Axiom proof_of_find_max_entail_wit_9 : find_max_entail_wit_9.
Axiom proof_of_find_max_entail_wit_10 : find_max_entail_wit_10.
Axiom proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Axiom proof_of_find_max_entail_wit_12_1 : find_max_entail_wit_12_1.
Axiom proof_of_find_max_entail_wit_12_2 : find_max_entail_wit_12_2.
Axiom proof_of_find_max_entail_wit_13 : find_max_entail_wit_13.
Axiom proof_of_find_max_entail_wit_14 : find_max_entail_wit_14.
Axiom proof_of_find_max_entail_wit_15 : find_max_entail_wit_15.
Axiom proof_of_find_max_entail_wit_16 : find_max_entail_wit_16.
Axiom proof_of_find_max_entail_wit_17_1 : find_max_entail_wit_17_1.
Axiom proof_of_find_max_entail_wit_17_2 : find_max_entail_wit_17_2.
Axiom proof_of_find_max_entail_wit_17_3 : find_max_entail_wit_17_3.
Axiom proof_of_find_max_entail_wit_17_4 : find_max_entail_wit_17_4.
Axiom proof_of_find_max_entail_wit_18 : find_max_entail_wit_18.
Axiom proof_of_find_max_entail_wit_19 : find_max_entail_wit_19.
Axiom proof_of_find_max_entail_wit_20 : find_max_entail_wit_20.
Axiom proof_of_find_max_entail_wit_21 : find_max_entail_wit_21.
Axiom proof_of_find_max_return_wit_1 : find_max_return_wit_1.
Axiom proof_of_find_max_partial_solve_wit_1 : find_max_partial_solve_wit_1.
Axiom proof_of_find_max_partial_solve_wit_2 : find_max_partial_solve_wit_2.
Axiom proof_of_find_max_partial_solve_wit_3 : find_max_partial_solve_wit_3.
Axiom proof_of_find_max_partial_solve_wit_4_pure : find_max_partial_solve_wit_4_pure.
Axiom proof_of_find_max_partial_solve_wit_4 : find_max_partial_solve_wit_4.
Axiom proof_of_find_max_partial_solve_wit_5 : find_max_partial_solve_wit_5.
Axiom proof_of_find_max_partial_solve_wit_6 : find_max_partial_solve_wit_6.
Axiom proof_of_find_max_partial_solve_wit_7 : find_max_partial_solve_wit_7.
Axiom proof_of_find_max_partial_solve_wit_8_pure : find_max_partial_solve_wit_8_pure.
Axiom proof_of_find_max_partial_solve_wit_8 : find_max_partial_solve_wit_8.

End VC_Correct.
