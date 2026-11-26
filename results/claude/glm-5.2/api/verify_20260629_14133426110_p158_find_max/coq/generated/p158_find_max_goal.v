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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (k <= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows 0 0 0 )) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (cur = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows 0 0 0 )) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (cur = 0)) (PreH14 : (i = 0)) (PreH15 : (j = 0)) (PreH16 : (len = 0)) (PreH17 : (ch = 0)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_14 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (0) (rows) ((@nil Z))))))) (PreH2 : (k < 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows 0 0 0 )) (PreH10 : (maxu = 0)) (PreH11 : (unique = 0)) (PreH12 : (cmp = 0)) (PreH13 : (best_idx = 0)) (PreH14 : (cur = 0)) (PreH15 : (i = 0)) (PreH16 : (j = 0)) (PreH17 : (len = 0)) (PreH18 : (ch = 0)) (PreH19 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_15 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (0) (rows) ((@nil Z))))))) (PreH2 : (k < 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows 0 0 0 )) (PreH10 : (maxu = 0)) (PreH11 : (unique = 0)) (PreH12 : (cmp = 0)) (PreH13 : (best_idx = 0)) (PreH14 : (cur = 0)) (PreH15 : (i = 0)) (PreH16 : (j = 0)) (PreH17 : (len = 0)) (PreH18 : (ch = 0)) (PreH19 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_16 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows 0 0 0 )) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (cur = 0)) (PreH14 : (i = 0)) (PreH15 : (j = 0)) (PreH16 : (len = 0)) (PreH17 : (ch = 0)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (ch: Z) (len: Z) (k: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : ((Zlength (seen_l)) = 128)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_18 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (ch: Z) (len: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (k <= 128)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) (PreH12 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_19 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (ch: Z) (len: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_20 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (ch: Z) (len: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_21 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (ch: Z) (len: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_22 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (cmp: Z) (j: Z) (k: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_23 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (cmp: Z) (j: Z) (k: Z) (ch: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_24 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (cmp: Z) (k: Z) (ch: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_25 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (cmp: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= ch)) (PreH3 : (ch < 128)) (PreH4 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH5 : (0 <= j)) (PreH6 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH19 : (unique <= 128)) (PreH20 : (0 <= max)) (PreH21 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_26 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (cmp: Z) (k: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_27 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (cmp: Z) (k: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
.

Definition find_max_safety_wit_28 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (cmp: Z) (k: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_29 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (cmp: Z) (k: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_30 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (cmp: Z) (k: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_31 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (cmp: Z) (k: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_32 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (cmp: Z) (k: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_33 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (ch: Z) (retval: Z) (PreH1 : (strcmp_result payload_i payload_best retval )) (PreH2 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH3 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < i)) (PreH8 : (i <> best_idx)) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH17 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH18 : (valid_string payload_i )) (PreH19 : (valid_string payload_best )) (PreH20 : ((string_length (payload_i)) < INT_MAX)) (PreH21 : ((string_length (payload_best)) < INT_MAX)) (PreH22 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH23 : (unique = maxu)) (PreH24 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) (PreH25 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH26 : (j = len)) (PreH27 : (k = 128)) ,
  (store_string row_ptr payload_i )
  **  (store_string max_ptr payload_best )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> max_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_34 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_35 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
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
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 0 0 ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 0 (zeros (0)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr_2 rows )
|--
  EX (seen_l: (@list Z)) ,
  “ ((zeros (0)) = (@nil Z)) ” 
  &&  “ (row_ptr = row_ptr_2) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 0 0 ) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (0) (rows) ((@nil Z))))))) (PreH2 : (k < 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows 0 0 0 )) (PreH10 : (maxu = 0)) (PreH11 : (unique = 0)) (PreH12 : (cmp = 0)) (PreH13 : (best_idx = 0)) (PreH14 : (cur = 0)) (PreH15 : (i = 0)) (PreH16 : (j = 0)) (PreH17 : (len = 0)) (PreH18 : (ch = 0)) (PreH19 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 0 0 ) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (zeros ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (0) (rows) ((@nil Z))))))) (PreH2 : (k < 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows 0 0 0 )) (PreH10 : (maxu = 0)) (PreH11 : (unique = 0)) (PreH12 : (cmp = 0)) (PreH13 : (best_idx = 0)) (PreH14 : (cur = 0)) (PreH15 : (i = 0)) (PreH16 : (j = 0)) (PreH17 : (len = 0)) (PreH18 : (ch = 0)) (PreH19 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  EX (seen_l: (@list Z)) ,
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 0 0 ) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  emp
).

Definition find_max_entail_wit_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows 0 0 0 )) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (cur = 0)) (PreH14 : (i = 0)) (PreH15 : (j = 0)) (PreH16 : (len = 0)) (PreH17 : (ch = 0)) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= cur) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (0) (rows) ((@nil Z))))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows 0 0 0 )) (PreH10 : (maxu = 0)) (PreH11 : (unique = 0)) (PreH12 : (cmp = 0)) (PreH13 : (best_idx = 0)) (PreH14 : (cur = 0)) (PreH15 : (i = 0)) (PreH16 : (j = 0)) (PreH17 : (len = 0)) (PreH18 : (ch = 0)) (PreH19 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= cur) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 0 (zeros (0)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ ((zeros (0)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
).

Definition find_max_entail_wit_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (zeros ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  EX (seen_l: (@list Z)) ,
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  emp
).

Definition find_max_entail_wit_6 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= cur)) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  EX (payload: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (payload = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (payload))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr payload )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= cur)) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
).

Definition find_max_entail_wit_6_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= cur)) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_entail_wit_6_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= cur)) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_6_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= cur)) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition find_max_entail_wit_6_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= cur)) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition find_max_entail_wit_6_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (0 <= max)) (PreH13 : (0 <= cur)) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
.

Definition find_max_entail_wit_7 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length (payload)))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (payload = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= max)) (PreH15 : (k = 128)) ,
  (store_string row_ptr payload )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length (payload)))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (payload = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= max)) (PreH15 : (k = 128)) ,
  (CharArray.full row_ptr ((string_length (payload)) + 1 ) (c_string (payload)) )
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_7_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length (payload)))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (payload = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= max)) (PreH15 : (k = 128)) ,
  (CharArray.full row_ptr ((string_length (payload)) + 1 ) (c_string (payload)) )
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_entail_wit_8 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l 0 ) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ” 
  &&  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  TT && emp 
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ” 
  &&  “ (0 <= len) ”
  &&  emp
).

Definition find_max_entail_wit_8_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  TT && emp 
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_8_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  TT && emp 
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ”
.

Definition find_max_entail_wit_8_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ”
.

Definition find_max_entail_wit_8_split_goal_4 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (len: Z) (max: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= max)) (PreH12 : (k = 128)) ,
  TT && emp 
|--
  “ (0 <= len) ”
.

Definition find_max_entail_wit_9 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (row_ptr: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (Znth j (Znth (i) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) < 128) ” 
  &&  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  TT && emp 
|--
  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0))) ” 
  &&  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) < 128) ” 
  &&  “ (0 <= (Znth j (Znth (i) (rows) ((@nil Z))) 0)) ”
  &&  emp
).

Definition find_max_entail_wit_9_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  TT && emp 
|--
  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0))) ”
.

Definition find_max_entail_wit_9_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  TT && emp 
|--
  “ ((Znth j (Znth (i) (rows) ((@nil Z))) 0) < 128) ”
.

Definition find_max_entail_wit_9_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  TT && emp 
|--
  “ (0 <= (Znth j (Znth (i) (rows) ((@nil Z))) 0)) ”
.

Definition find_max_entail_wit_10_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l_2)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l (unique + 1 ) ) ” 
  &&  “ ((unique + 1 ) <= 128) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ” 
  &&  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((unique + 1 ) <= 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ” 
  &&  “ ((j + 1 ) <= len) ”
  &&  emp
).

Definition find_max_entail_wit_10_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_10_1_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ ((unique + 1 ) <= 128) ”
.

Definition find_max_entail_wit_10_1_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ”
.

Definition find_max_entail_wit_10_1_split_goal_4 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ ((j + 1 ) <= len) ”
.

Definition find_max_entail_wit_10_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l unique ) ” 
  &&  “ (unique <= 128) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ” 
  &&  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ” 
  &&  “ ((j + 1 ) <= len) ”
  &&  emp
).

Definition find_max_entail_wit_10_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ ((j + 1 ) < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_10_2_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
.

Definition find_max_entail_wit_10_2_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  TT && emp 
|--
  “ ((j + 1 ) <= len) ”
.

Definition find_max_entail_wit_11 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (row_ptr: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= max) ” 
  &&  “ (j = len) ” 
  &&  “ (k = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique ) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition find_max_entail_wit_11_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique ) ”
.

Definition find_max_entail_wit_11_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  TT && emp 
|--
  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_12 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (i <> best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= max)) (PreH15 : (j = len)) (PreH16 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= max) ” 
  &&  “ (j = len) ” 
  &&  “ (k = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i <> best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (best_idx < i) ” 
  &&  “ (0 <= best_idx) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_12_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i <> best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (best_idx < i) ”
.

Definition find_max_entail_wit_12_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i <> best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= best_idx) ”
.

Definition find_max_entail_wit_12_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i <> best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_13 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < i)) (PreH5 : (i <> best_idx)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (unique = maxu)) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (j = len) ” 
  &&  “ (k = 128) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (CharArray.full max (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < words_size_pre)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < i)) (PreH6 : (i <> best_idx)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (unique = maxu)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : (0 <= max)) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
|--
  “ (max = row_ptr_2) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max rows )
  **  (CharArray.full max (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_13_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < words_size_pre)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < i)) (PreH6 : (i <> best_idx)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (unique = maxu)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : (0 <= max)) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
|--
  “ (max = row_ptr_2) ”
.

Definition find_max_entail_wit_13_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < words_size_pre)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < i)) (PreH6 : (i <> best_idx)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (unique = maxu)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : (0 <= max)) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
|--
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max rows )
  **  (CharArray.full max (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_entail_wit_14 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < i)) (PreH5 : (i <> best_idx)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (unique = maxu)) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (j = len)) (PreH16 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z))  (payload_best: (@list Z))  (payload_i: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i))) ” 
  &&  “ ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best))) ” 
  &&  “ (valid_string payload_i ) ” 
  &&  “ (valid_string payload_best ) ” 
  &&  “ ((string_length (payload_i)) < INT_MAX) ” 
  &&  “ ((string_length (payload_best)) < INT_MAX) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (j = len) ” 
  &&  “ (k = 128) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
  **  (store_string row_ptr payload_i )
  **  (store_string max_ptr payload_best )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < i)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (best_idx) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full max_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
).

Definition find_max_entail_wit_14_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < i)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_entail_wit_14_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < i)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_entail_wit_14_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < i)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_14_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < i)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_14_split_goal_5 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < i)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Znth (best_idx) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))))) ”
.

Definition find_max_entail_wit_14_split_goal_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < i)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition find_max_entail_wit_14_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < i)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (unique = maxu)) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (CharArray.full max_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full max_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
.

Definition find_max_entail_wit_15_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= max)) (PreH15 : (j = len)) (PreH16 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= row_ptr) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= row_ptr) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_15_1_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_15_1_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_15_1_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= max)) (PreH16 : (j = len)) (PreH17 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_15_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= max)) (PreH14 : (j = len)) (PreH15 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= row_ptr) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= max)) (PreH15 : (j = len)) (PreH16 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= row_ptr) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_15_2_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= max)) (PreH15 : (j = len)) (PreH16 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_15_2_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= max)) (PreH15 : (j = len)) (PreH16 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_15_2_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= max)) (PreH15 : (j = len)) (PreH16 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_15_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (store_string row_ptr payload_i )
  **  (store_string max_ptr payload_best )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (0 <= max_ptr) ” 
  &&  “ (0 <= row_ptr) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  “ (0 <= row_ptr) ” 
  &&  “ (0 <= max_ptr) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_15_3_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_15_3_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  “ (0 <= max_ptr) ”
.

Definition find_max_entail_wit_15_3_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_15_3_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_15_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (store_string row_ptr payload_i )
  **  (store_string max_ptr payload_best )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= row_ptr) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  “ (0 <= row_ptr) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_15_4_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_15_4_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_15_4_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ”
.

Definition find_max_entail_wit_15_4_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result payload_i payload_best retval )) (PreH3 : (0 <= ((string_length (payload_best)) + 1 ))) (PreH4 : (0 <= ((string_length (payload_i)) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < i)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH18 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH19 : (valid_string payload_i )) (PreH20 : (valid_string payload_best )) (PreH21 : ((string_length (payload_i)) < INT_MAX)) (PreH22 : ((string_length (payload_best)) < INT_MAX)) (PreH23 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH24 : (unique = maxu)) (PreH25 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH26 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH27 : (j = len)) (PreH28 : (k = 128)) ,
  (CharArray.full max_ptr ((string_length (payload_best)) + 1 ) (c_string (payload_best)) )
  **  (CharArray.full row_ptr ((string_length (payload_i)) + 1 ) (c_string (payload_i)) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_15_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 <= i)) (PreH3 : (i < words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= max)) (PreH13 : (j = len)) (PreH14 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (0 <= row_ptr) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= max)) (PreH14 : (j = len)) (PreH15 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= row_ptr) ” 
  &&  “ (0 <= row_ptr) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_15_5_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= max)) (PreH14 : (j = len)) (PreH15 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_15_5_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= max)) (PreH14 : (j = len)) (PreH15 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= row_ptr) ”
.

Definition find_max_entail_wit_15_5_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= max)) (PreH14 : (j = len)) (PreH15 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
.

Definition find_max_entail_wit_15_5_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (len: Z) (max: Z) (j: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (unique > maxu)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= max)) (PreH14 : (j = len)) (PreH15 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_16 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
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
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) ,
  TT && emp 
|--
  “ ((Zlength (seen_l_2)) = 128) ”
  &&  emp
).

Definition find_max_entail_wit_16_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows (i + 1 ) best_idx maxu )) (PreH8 : (0 <= max)) (PreH9 : (0 <= cur)) ,
  TT && emp 
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_17 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i = words_size_pre) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
  &&  emp
).

Definition find_max_entail_wit_17_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (best_idx < words_size_pre) ”
.

Definition find_max_entail_wit_17_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (0 <= best_idx) ”
.

Definition find_max_entail_wit_17_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
.

Definition find_max_entail_wit_18 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (maxu: Z) (best_idx: Z) (i: Z) (max: Z) (cur: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i = words_size_pre)) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (i = words_size_pre) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (best_idx: Z) (i: Z) (max: Z) (cur: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i = words_size_pre)) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
|--
  “ (problem_158_spec_z rows best_idx ) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_18_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (best_idx: Z) (i: Z) (max: Z) (cur: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i = words_size_pre)) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
|--
  “ (problem_158_spec_z rows best_idx ) ”
.

Definition find_max_entail_wit_18_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (best_idx: Z) (i: Z) (max: Z) (cur: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i = words_size_pre)) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition find_max_entail_wit_18_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (best_idx: Z) (i: Z) (max: Z) (cur: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i = words_size_pre)) (PreH10 : (0 <= max)) (PreH11 : (0 <= cur)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
|--
  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
.

Definition find_max_return_wit_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (best_idx_2: Z) (cur: Z) (i: Z) (PreH1 : (0 <= best_idx_2)) (PreH2 : (best_idx_2 < words_size_pre)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (problem_158_spec_z rows best_idx_2 )) (PreH6 : (0 <= cur)) (PreH7 : (i = words_size_pre)) ,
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
.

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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows 0 0 0 )) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (cur = 0)) (PreH14 : (i = 0)) (PreH15 : (j = 0)) (PreH16 : (len = 0)) (PreH17 : (ch = 0)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
|--
  “ (0 <= (Zlength ((Znth (0) (rows) ((@nil Z)))))) ” 
  &&  “ (k < 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 0 0 ) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre 0 row_ptr rows )
  **  (((words_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
.

Definition find_max_partial_solve_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (k < 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cur: Z) (max: Z) (best_idx: Z) (maxu: Z) (i: Z) (k: Z)  __default__List_Z (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (0 <= max)) (PreH12 : (0 <= cur)) (PreH13 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (k >= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
.

Definition find_max_partial_solve_wit_5_pure := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (cmp: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (payload = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload)))) (PreH10 : (valid_string payload )) (PreH11 : ((string_length (payload)) < INT_MAX)) (PreH12 : (0 <= max)) (PreH13 : (k = 128)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr payload )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_5_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (max: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (payload = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload)))) (PreH10 : (valid_string payload )) (PreH11 : ((string_length (payload)) < INT_MAX)) (PreH12 : (0 <= max)) (PreH13 : (k = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr payload )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (payload)) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (payload = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (payload))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (store_string row_ptr payload )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
.

Definition find_max_partial_solve_wit_5 := find_max_partial_solve_wit_5_pure -> find_max_partial_solve_wit_5_aux.

Definition find_max_partial_solve_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (max: Z) (seen_l: (@list Z)) (unique: Z) (row_ptr: Z) (best_idx: Z) (maxu: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH15 : (unique <= 128)) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= max)) (PreH19 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (j < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ” 
  &&  “ (unique <= 128) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ” 
  &&  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (((row_ptr + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (Znth (i) (rows) ((@nil Z))) 0))
  **  (CharArray.missing_i row_ptr j 0 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_7 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : (0 <= ch)) (PreH2 : (ch < 128)) (PreH3 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH18 : (unique <= 128)) (PreH19 : (0 <= max)) (PreH20 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |-> (Znth ch seen_l 0))
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_partial_solve_wit_8 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (seen_l: (@list Z)) (ch: Z) (i: Z) (j: Z) (maxu: Z) (best_idx: Z) (len: Z) (unique: Z) (max: Z) (k: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= ch)) (PreH4 : (ch < 128)) (PreH5 : (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) (PreH6 : (0 <= j)) (PreH7 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 ))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH20 : (unique <= 128)) (PreH21 : (0 <= max)) (PreH22 : (k = 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Znth ch seen_l 0) = 0) ” 
  &&  “ (0 <= (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (ch = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = (len + 1 )) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= max) ” 
  &&  “ (k = 128) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_partial_solve_wit_9_pure := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (cmp: Z) (j: Z) (k: Z) (ch: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < i)) (PreH5 : (i <> best_idx)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH14 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH15 : (valid_string payload_i )) (PreH16 : (valid_string payload_best )) (PreH17 : ((string_length (payload_i)) < INT_MAX)) (PreH18 : ((string_length (payload_best)) < INT_MAX)) (PreH19 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : (unique = maxu)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (j = len)) (PreH24 : (k = 128)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> max_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
  **  (store_string row_ptr payload_i )
  **  (store_string max_ptr payload_best )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string payload_i ) ” 
  &&  “ (valid_string payload_best ) ” 
  &&  “ ((string_length (payload_i)) < INT_MAX) ” 
  &&  “ ((string_length (payload_best)) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_9_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max_ptr: Z) (payload_i: (@list Z)) (payload_best: (@list Z)) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (len: Z) (j: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < i)) (PreH5 : (i <> best_idx)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i)))) (PreH14 : ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best)))) (PreH15 : (valid_string payload_i )) (PreH16 : (valid_string payload_best )) (PreH17 : ((string_length (payload_i)) < INT_MAX)) (PreH18 : ((string_length (payload_best)) < INT_MAX)) (PreH19 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : (unique = maxu)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) (PreH22 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH23 : (j = len)) (PreH24 : (k = 128)) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
  **  (store_string row_ptr payload_i )
  **  (store_string max_ptr payload_best )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string payload_i ) ” 
  &&  “ (valid_string payload_best ) ” 
  &&  “ ((string_length (payload_i)) < INT_MAX) ” 
  &&  “ ((string_length (payload_best)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (payload_best)) + 1 )) ” 
  &&  “ (0 <= ((string_length (payload_i)) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (payload_i = (row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (payload_best = (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (payload_i))) ” 
  &&  “ ((Znth (best_idx) (rows) ((@nil Z))) = (c_string (payload_best))) ” 
  &&  “ (valid_string payload_i ) ” 
  &&  “ (valid_string payload_best ) ” 
  &&  “ ((string_length (payload_i)) < INT_MAX) ” 
  &&  “ ((string_length (payload_best)) < INT_MAX) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique ) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (j = len) ” 
  &&  “ (k = 128) ”
  &&  (store_string row_ptr payload_i )
  **  (store_string max_ptr payload_best )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx max_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_partial_solve_wit_9 := find_max_partial_solve_wit_9_pure -> find_max_partial_solve_wit_9_aux.

Definition find_max_partial_solve_wit_10 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (maxu: Z) (best_idx: Z) (i: Z) (max: Z) (cur: Z)  __default__List_Z (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (i = words_size_pre)) (PreH9 : (0 <= max)) (PreH10 : (0 <= cur)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth best_idx rows __default__List_Z)))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i = words_size_pre) ” 
  &&  “ (0 <= max) ” 
  &&  “ (0 <= cur) ”
  &&  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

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
Axiom proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Axiom proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Axiom proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Axiom proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Axiom proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Axiom proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Axiom proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Axiom proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Axiom proof_of_find_max_entail_wit_9 : find_max_entail_wit_9.
Axiom proof_of_find_max_entail_wit_10_1 : find_max_entail_wit_10_1.
Axiom proof_of_find_max_entail_wit_10_2 : find_max_entail_wit_10_2.
Axiom proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Axiom proof_of_find_max_entail_wit_12 : find_max_entail_wit_12.
Axiom proof_of_find_max_entail_wit_13 : find_max_entail_wit_13.
Axiom proof_of_find_max_entail_wit_14 : find_max_entail_wit_14.
Axiom proof_of_find_max_entail_wit_15_1 : find_max_entail_wit_15_1.
Axiom proof_of_find_max_entail_wit_15_2 : find_max_entail_wit_15_2.
Axiom proof_of_find_max_entail_wit_15_3 : find_max_entail_wit_15_3.
Axiom proof_of_find_max_entail_wit_15_4 : find_max_entail_wit_15_4.
Axiom proof_of_find_max_entail_wit_15_5 : find_max_entail_wit_15_5.
Axiom proof_of_find_max_entail_wit_16 : find_max_entail_wit_16.
Axiom proof_of_find_max_entail_wit_17 : find_max_entail_wit_17.
Axiom proof_of_find_max_entail_wit_18 : find_max_entail_wit_18.
Axiom proof_of_find_max_return_wit_1 : find_max_return_wit_1.
Axiom proof_of_find_max_partial_solve_wit_1 : find_max_partial_solve_wit_1.
Axiom proof_of_find_max_partial_solve_wit_2 : find_max_partial_solve_wit_2.
Axiom proof_of_find_max_partial_solve_wit_3 : find_max_partial_solve_wit_3.
Axiom proof_of_find_max_partial_solve_wit_4 : find_max_partial_solve_wit_4.
Axiom proof_of_find_max_partial_solve_wit_5_pure : find_max_partial_solve_wit_5_pure.
Axiom proof_of_find_max_partial_solve_wit_5 : find_max_partial_solve_wit_5.
Axiom proof_of_find_max_partial_solve_wit_6 : find_max_partial_solve_wit_6.
Axiom proof_of_find_max_partial_solve_wit_7 : find_max_partial_solve_wit_7.
Axiom proof_of_find_max_partial_solve_wit_8 : find_max_partial_solve_wit_8.
Axiom proof_of_find_max_partial_solve_wit_9_pure : find_max_partial_solve_wit_9_pure.
Axiom proof_of_find_max_partial_solve_wit_9 : find_max_partial_solve_wit_9.
Axiom proof_of_find_max_partial_solve_wit_10 : find_max_partial_solve_wit_10.

End VC_Correct.
