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
  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "unique" ) )) # Int  |->_)
  **  ((( &( "maxu" ) )) # Int  |->_)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "unique" ) )) # Int  |->_)
  **  ((( &( "maxu" ) )) # Int  |->_)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "unique" ) )) # Int  |->_)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_12 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (PreH1 : (maxu = 0)) (PreH2 : (unique = 0)) (PreH3 : (cmp = 0)) (PreH4 : (best_idx = 0)) (PreH5 : (cur = 0)) (PreH6 : (i = 0)) (PreH7 : (j = 0)) (PreH8 : (len = 0)) (PreH9 : (ch = 0)) (PreH10 : (0 <= k)) (PreH11 : (k <= 128)) (PreH12 : (0 <= words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (reset_prefix_state_158 k (zeros (128)) )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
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
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (PreH1 : (k < 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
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
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_14 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (PreH1 : (k < 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.seg ( &( "seen_arr" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) (k + 1 ) 128 )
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
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_15 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (PreH1 : (k < 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.seg ( &( "seen_arr" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) (k + 1 ) 128 )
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
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_16 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (row_ptr: Z) (PreH1 : (k >= 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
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
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch: Z) (len: Z) (j: Z) (k: Z) (cmp_v: Z) (cur_v: Z) (max_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (k = 128)) (PreH13 : (0 <= j)) (PreH14 : (j <= INT_MAX)) (PreH15 : (0 <= len)) (PreH16 : (len <= INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (rows_well_formed_158 rows words_size_pre )) (PreH20 : (problem_158_pre_z rows )) (PreH21 : (best_prefix_state_158 rows i best_idx maxu )) (PreH22 : (reset_prefix_state_158 128 seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_18 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (len_v: Z) (j_v: Z) (cmp_v: Z) (cur_v: Z) (k: Z) (max_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < words_size_pre)) (PreH7 : (0 <= maxu)) (PreH8 : (maxu <= 128)) (PreH9 : (0 <= unique_v)) (PreH10 : (unique_v <= 128)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_19 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (len_v: Z) (j_v: Z) (cmp_v: Z) (cur_v: Z) (k: Z) (max_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_20 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (len_v: Z) (j_v: Z) (cmp_v: Z) (cur_v: Z) (k: Z) (max_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_21 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (len_v: Z) (j_v: Z) (cmp_v: Z) (cur_v: Z) (k: Z) (max_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_22 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (cmp_v: Z) (unique_v: Z) (max_v: Z) (j_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (k = 128)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 128 seen_l )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_23 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (cmp_v: Z) (max_v: Z) (j_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (k = 128)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 128 seen_l )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_24 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (cmp_v: Z) (max_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (k = 128)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 128 seen_l )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_25 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (cmp_v: Z) (max_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique_v)) (PreH12 : (unique_v <= 128)) (PreH13 : (k = 128)) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (0 <= ch)) (PreH18 : (ch < 128)) (PreH19 : (rows_well_formed_158 rows words_size_pre )) (PreH20 : (problem_158_pre_z rows )) (PreH21 : (best_prefix_state_158 rows i best_idx maxu )) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_26 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (cmp_v: Z) (max_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_27 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (cmp_v: Z) (max_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((unique_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique_v + 1 )) ”
.

Definition find_max_safety_wit_28 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (cmp_v: Z) (max_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_29 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (cmp_v: Z) (max_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> (unique_v + 1 ))
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_30 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (cmp_v: Z) (max_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> (unique_v + 1 ))
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_31 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (cmp_v: Z) (max_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_32 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (cmp_v: Z) (max_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_33 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH5 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (unique = maxu)) (PreH16 : (rows_well_formed_158 rows words_size_pre )) (PreH17 : (problem_158_pre_z rows )) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_34 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (unique > maxu)) (PreH2 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_35 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (unique > maxu)) (PreH2 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_36 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (retval < 0)) (PreH3 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < words_size_pre)) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < words_size_pre)) (PreH15 : (i <> best_idx)) (PreH16 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : (unique = maxu)) (PreH18 : (rows_well_formed_158 rows words_size_pre )) (PreH19 : (problem_158_pre_z rows )) (PreH20 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_37 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (retval < 0)) (PreH3 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < words_size_pre)) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < words_size_pre)) (PreH15 : (i <> best_idx)) (PreH16 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : (unique = maxu)) (PreH18 : (rows_well_formed_158 rows words_size_pre )) (PreH19 : (problem_158_pre_z rows )) (PreH20 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_38 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (i <> best_idx)) (PreH15 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : (unique = maxu)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_39 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (i <> best_idx)) (PreH15 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : (unique = maxu)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_40 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (max_v: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_41 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (max_v: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_42 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (max_v: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (rows_well_formed_158 rows words_size_pre )) (PreH17 : (problem_158_pre_z rows )) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_43 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (max_v: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (rows_well_formed_158 rows words_size_pre )) (PreH17 : (problem_158_pre_z rows )) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_entail_wit_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
|--
  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ”
  &&  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (len: Z) (ch: Z) (k: Z) (PreH1 : (maxu = 0)) (PreH2 : (unique = 0)) (PreH3 : (cmp = 0)) (PreH4 : (best_idx = 0)) (PreH5 : (cur = 0)) (PreH6 : (i = 0)) (PreH7 : (j = 0)) (PreH8 : (len = 0)) (PreH9 : (ch = 0)) (PreH10 : (k = 0)) (PreH11 : (0 <= words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) ,
  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (reset_prefix_state_158 k (zeros (128)) ) ”
  &&  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (len: Z) (ch: Z) (k: Z) (PreH1 : (maxu = 0)) (PreH2 : (unique = 0)) (PreH3 : (cmp = 0)) (PreH4 : (best_idx = 0)) (PreH5 : (cur = 0)) (PreH6 : (i = 0)) (PreH7 : (j = 0)) (PreH8 : (len = 0)) (PreH9 : (ch = 0)) (PreH10 : (k = 0)) (PreH11 : (0 <= words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) ,
  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
|--
  “ (reset_prefix_state_158 k (zeros (128)) ) ”
  &&  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) k 128 )
).

Definition find_max_entail_wit_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (len: Z) (ch: Z) (k: Z) (PreH1 : (maxu = 0)) (PreH2 : (unique = 0)) (PreH3 : (cmp = 0)) (PreH4 : (best_idx = 0)) (PreH5 : (cur = 0)) (PreH6 : (i = 0)) (PreH7 : (j = 0)) (PreH8 : (len = 0)) (PreH9 : (ch = 0)) (PreH10 : (k = 0)) (PreH11 : (0 <= words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) ,
  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
|--
  “ (reset_prefix_state_158 k (zeros (128)) ) ”
.

Definition find_max_entail_wit_2_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (len: Z) (ch: Z) (k: Z) (PreH1 : (maxu = 0)) (PreH2 : (unique = 0)) (PreH3 : (cmp = 0)) (PreH4 : (best_idx = 0)) (PreH5 : (cur = 0)) (PreH6 : (i = 0)) (PreH7 : (j = 0)) (PreH8 : (len = 0)) (PreH9 : (ch = 0)) (PreH10 : (k = 0)) (PreH11 : (0 <= words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) ,
  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
|--
  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) k 128 )
.

Definition find_max_entail_wit_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.seg ( &( "seen_arr" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) (zeros (128)) ) ”
  &&  (IntArray.seg ( &( "seen_arr" ) ) 0 (k + 1 ) (zeros ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (zeros (128)) ) ” 
  &&  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ”
  &&  emp
).

Definition find_max_entail_wit_3_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (zeros (128)) ) ”
.

Definition find_max_entail_wit_3_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  TT && emp 
|--
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ”
.

Definition find_max_entail_wit_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
).

Definition find_max_entail_wit_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (k = 128)) (PreH13 : (0 <= j)) (PreH14 : (j <= INT_MAX)) (PreH15 : (0 <= len)) (PreH16 : (len <= INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (rows_well_formed_158 rows words_size_pre )) (PreH20 : (problem_158_pre_z rows )) (PreH21 : (best_prefix_state_158 rows i best_idx maxu )) (PreH22 : (reset_prefix_state_158 128 seen_l_2 )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique_v) ” 
  &&  “ (unique_v <= 128) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (k = 128)) (PreH13 : (0 <= j)) (PreH14 : (j <= INT_MAX)) (PreH15 : (0 <= len)) (PreH16 : (len <= INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (rows_well_formed_158 rows words_size_pre )) (PreH20 : (problem_158_pre_z rows )) (PreH21 : (best_prefix_state_158 rows i best_idx maxu )) (PreH22 : (reset_prefix_state_158 128 seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen_l_2 ) ”
  &&  emp
).

Definition find_max_entail_wit_5_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (k = 128)) (PreH13 : (0 <= j)) (PreH14 : (j <= INT_MAX)) (PreH15 : (0 <= len)) (PreH16 : (len <= INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (rows_well_formed_158 rows words_size_pre )) (PreH20 : (problem_158_pre_z rows )) (PreH21 : (best_prefix_state_158 rows i best_idx maxu )) (PreH22 : (reset_prefix_state_158 128 seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen_l_2 ) ”
.

Definition find_max_entail_wit_6 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 (replace_Znth (k) (0) (seen_l_2)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique_v) ” 
  &&  “ (unique_v <= 128) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
  &&  emp
).

Definition find_max_entail_wit_6_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
.

Definition find_max_entail_wit_7 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z)  (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique_v)) (PreH12 : (unique_v <= 128)) (PreH13 : (0 <= k)) (PreH14 : (k <= 128)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition find_max_entail_wit_7_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique_v)) (PreH12 : (unique_v <= 128)) (PreH13 : (0 <= k)) (PreH14 : (k <= 128)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (reset_prefix_state_158 128 seen_l_2 ) ”
.

Definition find_max_entail_wit_7_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique_v)) (PreH12 : (unique_v <= 128)) (PreH13 : (0 <= k)) (PreH14 : (k <= 128)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition find_max_entail_wit_8 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (k = 128)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 128 seen_l_2 )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l 0 ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (k = 128)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 128 seen_l_2 )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l_2 0 ) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition find_max_entail_wit_8_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (k = 128)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 128 seen_l_2 )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l_2 0 ) ”
.

Definition find_max_entail_wit_8_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (k = 128)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 128 seen_l_2 )) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition find_max_entail_wit_9 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (len: Z) (row_ptr: Z) (PreH1 : (j < len)) (PreH2 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique_v)) (PreH12 : (unique_v <= 128)) (PreH13 : (k = 128)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (rows_well_formed_158 rows words_size_pre )) (PreH17 : (problem_158_pre_z rows )) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique_v) ” 
  &&  “ (unique_v <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
  &&  emp
).

Definition find_max_entail_wit_9_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ”
.

Definition find_max_entail_wit_9_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ”
.

Definition find_max_entail_wit_9_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
.

Definition find_max_entail_wit_10_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 (replace_Znth (ch) (1) (seen_l_2)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= (unique_v + 1 )) ” 
  &&  “ ((unique_v + 1 ) <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l (unique_v + 1 ) ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique_v + 1 ) ) ” 
  &&  “ ((unique_v + 1 ) <= 128) ”
  &&  emp
).

Definition find_max_entail_wit_10_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique_v + 1 ) ) ”
.

Definition find_max_entail_wit_10_1_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ ((unique_v + 1 ) <= 128) ”
.

Definition find_max_entail_wit_10_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique_v) ” 
  &&  “ (unique_v <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l unique_v ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique_v ) ”
  &&  emp
).

Definition find_max_entail_wit_10_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique_v ) ”
.

Definition find_max_entail_wit_11 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (k: Z) (cmp_v: Z) (ch_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (len: Z) (row_ptr: Z) (PreH1 : (j >= len)) (PreH2 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique_v)) (PreH12 : (unique_v <= 128)) (PreH13 : (k = 128)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (rows_well_formed_158 rows words_size_pre )) (PreH17 : (problem_158_pre_z rows )) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique_v = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique_v) ” 
  &&  “ (unique_v <= 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (k: Z) (cmp_v: Z) (ch_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (len: Z) (PreH1 : (j <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cmp_v <= INT_MAX)) (PreH4 : (ch_v <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (k >= INT_MIN)) (PreH7 : (cmp_v >= INT_MIN)) (PreH8 : (ch_v >= INT_MIN)) (PreH9 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH10 : (j >= len)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < words_size_pre)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) (PreH20 : (0 <= unique_v)) (PreH21 : (unique_v <= 128)) (PreH22 : (k = 128)) (PreH23 : (0 <= j)) (PreH24 : (j <= len)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (best_prefix_state_158 rows i best_idx maxu )) (PreH28 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (unique_v = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition find_max_entail_wit_11_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (j: Z) (k: Z) (cmp_v: Z) (ch_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (len: Z) (PreH1 : (j <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cmp_v <= INT_MAX)) (PreH4 : (ch_v <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (k >= INT_MIN)) (PreH7 : (cmp_v >= INT_MIN)) (PreH8 : (ch_v >= INT_MIN)) (PreH9 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH10 : (j >= len)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < words_size_pre)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < words_size_pre)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) (PreH20 : (0 <= unique_v)) (PreH21 : (unique_v <= 128)) (PreH22 : (k = 128)) (PreH23 : (0 <= j)) (PreH24 : (j <= len)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (best_prefix_state_158 rows i best_idx maxu )) (PreH28 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique_v )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (unique_v = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_12 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (i <> best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (rows_well_formed_158 rows words_size_pre )) (PreH17 : (problem_158_pre_z rows )) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  EX (seen_l: (@list Z))  (best_ptr: Z)  (cmp_v: Z) ,
  “ (best_ptr = (Znth (best_idx) ((@nil Z)) (0))) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i <> best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
|--
  EX (cmp_v: Z) ,
  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharArray.full (Znth (best_idx) ((@nil Z)) (0)) ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx (Znth (best_idx) ((@nil Z)) (0)) rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> (Znth (best_idx) ((@nil Z)) (0)))
).

Definition find_max_entail_wit_13 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (i <> best_idx)) (PreH15 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : (unique = maxu)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ” 
  &&  “ (retval < 0) ” 
  &&  “ (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (best_ptr = (Znth (best_idx) ((@nil Z)) (0))) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (i <> best_idx)) (PreH15 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : (unique = maxu)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
|--
  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
).

Definition find_max_entail_wit_13_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (i <> best_idx)) (PreH15 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : (unique = maxu)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
|--
  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ”
.

Definition find_max_entail_wit_13_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (i <> best_idx)) (PreH15 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : (unique = maxu)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
|--
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
.

Definition find_max_entail_wit_14_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (unique > maxu)) (PreH2 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (j: Z)  (k: Z)  (cmp_v: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (ch: Z)  (j: Z)  (cmp_v: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> 128)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (retval < 0)) (PreH3 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < words_size_pre)) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < words_size_pre)) (PreH15 : (i <> best_idx)) (PreH16 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : (unique = maxu)) (PreH18 : (rows_well_formed_158 rows words_size_pre )) (PreH19 : (problem_158_pre_z rows )) (PreH20 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  EX (seen_l: (@list Z))  (ch: Z)  (j: Z)  (k: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (retval < 0)) (PreH3 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < words_size_pre)) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < words_size_pre)) (PreH15 : (i <> best_idx)) (PreH16 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH17 : (unique = maxu)) (PreH18 : (rows_well_formed_158 rows words_size_pre )) (PreH19 : (problem_158_pre_z rows )) (PreH20 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  EX (ch: Z)  (j: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "k" ) )) # Int  |-> 128)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (i <> best_idx)) (PreH15 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : (unique = maxu)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  EX (seen_l: (@list Z))  (ch: Z)  (j: Z)  (k: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (i <> best_idx)) (PreH15 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH16 : (unique = maxu)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  EX (ch: Z)  (j: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "k" ) )) # Int  |-> 128)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (j: Z)  (k: Z)  (cmp_v: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (rows_well_formed_158 rows words_size_pre )) (PreH17 : (problem_158_pre_z rows )) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (ch: Z)  (j: Z)  (cmp_v: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> 128)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (rows_well_formed_158 rows words_size_pre )) (PreH17 : (problem_158_pre_z rows )) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (j: Z)  (k: Z)  (cmp_v: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (len: Z) (i: Z) (unique: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (ch: Z)  (j: Z)  (cmp_v: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> 128)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_15 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (k: Z) (cmp_v: Z) (cur_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (k = 128)) (PreH13 : (0 <= j)) (PreH14 : (j <= INT_MAX)) (PreH15 : (0 <= len)) (PreH16 : (len <= INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (rows_well_formed_158 rows words_size_pre )) (PreH20 : (problem_158_pre_z rows )) (PreH21 : (best_prefix_state_158 rows i best_idx maxu )) (PreH22 : (reset_prefix_state_158 128 seen_l_2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ”
  &&  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (k: Z) (cmp_v: Z) (cur_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cmp_v <= INT_MAX)) (PreH4 : (unique_v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ch >= INT_MIN)) (PreH7 : (len >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (cmp_v >= INT_MIN)) (PreH11 : (unique_v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (i >= words_size_pre)) (PreH14 : (0 < words_size_pre)) (PreH15 : (words_size_pre <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i <= words_size_pre)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (0 <= unique_v)) (PreH23 : (unique_v <= 128)) (PreH24 : (k = 128)) (PreH25 : (0 <= j)) (PreH26 : (j <= INT_MAX)) (PreH27 : (0 <= len)) (PreH28 : (len <= INT_MAX)) (PreH29 : (0 <= ch)) (PreH30 : (ch <= 127)) (PreH31 : (rows_well_formed_158 rows words_size_pre )) (PreH32 : (problem_158_pre_z rows )) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) (PreH34 : (reset_prefix_state_158 128 seen_l_2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (problem_158_spec_z rows best_idx ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
  &&  emp
).

Definition find_max_entail_wit_15_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (k: Z) (cmp_v: Z) (cur_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cmp_v <= INT_MAX)) (PreH4 : (unique_v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ch >= INT_MIN)) (PreH7 : (len >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (cmp_v >= INT_MIN)) (PreH11 : (unique_v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (i >= words_size_pre)) (PreH14 : (0 < words_size_pre)) (PreH15 : (words_size_pre <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i <= words_size_pre)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (0 <= unique_v)) (PreH23 : (unique_v <= 128)) (PreH24 : (k = 128)) (PreH25 : (0 <= j)) (PreH26 : (j <= INT_MAX)) (PreH27 : (0 <= len)) (PreH28 : (len <= INT_MAX)) (PreH29 : (0 <= ch)) (PreH30 : (ch <= 127)) (PreH31 : (rows_well_formed_158 rows words_size_pre )) (PreH32 : (problem_158_pre_z rows )) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) (PreH34 : (reset_prefix_state_158 128 seen_l_2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (problem_158_spec_z rows best_idx ) ”
.

Definition find_max_entail_wit_15_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (k: Z) (cmp_v: Z) (cur_v: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cmp_v <= INT_MAX)) (PreH4 : (unique_v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ch >= INT_MIN)) (PreH7 : (len >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (cmp_v >= INT_MIN)) (PreH11 : (unique_v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (i >= words_size_pre)) (PreH14 : (0 < words_size_pre)) (PreH15 : (words_size_pre <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i <= words_size_pre)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < words_size_pre)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (0 <= unique_v)) (PreH23 : (unique_v <= 128)) (PreH24 : (k = 128)) (PreH25 : (0 <= j)) (PreH26 : (j <= INT_MAX)) (PreH27 : (0 <= len)) (PreH28 : (len <= INT_MAX)) (PreH29 : (0 <= ch)) (PreH30 : (ch <= 127)) (PreH31 : (rows_well_formed_158 rows words_size_pre )) (PreH32 : (problem_158_pre_z rows )) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) (PreH34 : (reset_prefix_state_158 128 seen_l_2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
.

Definition find_max_entail_wit_16 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < words_size_pre)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH9 : (problem_158_spec_z rows best_idx )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z))  (ch_v: Z)  (len_v: Z)  (k_v: Z)  (j_v: Z)  (i_v: Z)  (cmp_v: Z)  (unique_v: Z)  (cur_v: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < words_size_pre)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH9 : (problem_158_spec_z rows best_idx )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr_2 rows )
|--
  EX (ch_v: Z)  (len_v: Z)  (k_v: Z)  (j_v: Z)  (i_v: Z)  (cmp_v: Z)  (unique_v: Z)  (cur_v: Z) ,
  “ (row_ptr = row_ptr_2) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition find_max_return_wit_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (best_idx_v: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (0 <= best_idx_v)) (PreH4 : (best_idx_v < words_size_pre)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (problem_158_spec_z rows best_idx_v )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre best_idx_v row_ptr_2 rows )
  **  (((words_pre + (best_idx_v * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx_v) (rows) ((@nil Z))))) (Znth (best_idx_v) (rows) ((@nil Z))) )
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
  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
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
  **  (IntArray.undef_full ( &( "seen_arr" ) ) 128 )
.

Definition find_max_partial_solve_wit_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (maxu = 0)) (PreH3 : (unique = 0)) (PreH4 : (cmp = 0)) (PreH5 : (best_idx = 0)) (PreH6 : (cur = 0)) (PreH7 : (i = 0)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (ch = 0)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (0 <= words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (k < 128) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (reset_prefix_state_158 k (zeros (128)) ) ”
  &&  (((( &( "seen_arr" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "seen_arr" ) ) (k + 1 ) 128 )
  **  (IntArray.seg ( &( "seen_arr" ) ) 0 k (zeros (k)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique_v: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (k < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique_v) ” 
  &&  “ (unique_v <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((( &( "seen_arr" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen_arr" ) ) k 0 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_4_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (cmp_v: Z) (unique_v: Z) (max_v: Z) (j_v: Z) (len_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < words_size_pre)) (PreH7 : (0 <= maxu)) (PreH8 : (maxu <= 128)) (PreH9 : (k = 128)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (reset_prefix_state_158 128 seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (cmp_v: Z) (unique_v: Z) (max_v: Z) (j_v: Z) (len_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (ch_v <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (j_v <= INT_MAX)) (PreH5 : (cmp_v <= INT_MAX)) (PreH6 : (unique_v <= INT_MAX)) (PreH7 : (maxu <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (k >= INT_MIN)) (PreH12 : (ch_v >= INT_MIN)) (PreH13 : (len_v >= INT_MIN)) (PreH14 : (j_v >= INT_MIN)) (PreH15 : (cmp_v >= INT_MIN)) (PreH16 : (unique_v >= INT_MIN)) (PreH17 : (maxu >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 < words_size_pre)) (PreH23 : (words_size_pre <= 100)) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (0 <= best_idx)) (PreH27 : (best_idx < words_size_pre)) (PreH28 : (0 <= maxu)) (PreH29 : (maxu <= 128)) (PreH30 : (k = 128)) (PreH31 : (rows_well_formed_158 rows words_size_pre )) (PreH32 : (problem_158_pre_z rows )) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) (PreH34 : (reset_prefix_state_158 128 seen_l )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_4_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (cmp_v: Z) (unique_v: Z) (max_v: Z) (j_v: Z) (len_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (ch_v <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (j_v <= INT_MAX)) (PreH5 : (cmp_v <= INT_MAX)) (PreH6 : (unique_v <= INT_MAX)) (PreH7 : (maxu <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (k >= INT_MIN)) (PreH12 : (ch_v >= INT_MIN)) (PreH13 : (len_v >= INT_MIN)) (PreH14 : (j_v >= INT_MIN)) (PreH15 : (cmp_v >= INT_MIN)) (PreH16 : (unique_v >= INT_MIN)) (PreH17 : (maxu >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 < words_size_pre)) (PreH23 : (words_size_pre <= 100)) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (0 <= best_idx)) (PreH27 : (best_idx < words_size_pre)) (PreH28 : (0 <= maxu)) (PreH29 : (maxu <= 128)) (PreH30 : (k = 128)) (PreH31 : (rows_well_formed_158 rows words_size_pre )) (PreH32 : (problem_158_pre_z rows )) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) (PreH34 : (reset_prefix_state_158 128 seen_l )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_4_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (cmp_v: Z) (unique_v: Z) (max_v: Z) (j_v: Z) (len_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (ch_v <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (j_v <= INT_MAX)) (PreH5 : (cmp_v <= INT_MAX)) (PreH6 : (unique_v <= INT_MAX)) (PreH7 : (maxu <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (k >= INT_MIN)) (PreH12 : (ch_v >= INT_MIN)) (PreH13 : (len_v >= INT_MIN)) (PreH14 : (j_v >= INT_MIN)) (PreH15 : (cmp_v >= INT_MIN)) (PreH16 : (unique_v >= INT_MIN)) (PreH17 : (maxu >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 < words_size_pre)) (PreH23 : (words_size_pre <= 100)) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (0 <= best_idx)) (PreH27 : (best_idx < words_size_pre)) (PreH28 : (0 <= maxu)) (PreH29 : (maxu <= 128)) (PreH30 : (k = 128)) (PreH31 : (rows_well_formed_158 rows words_size_pre )) (PreH32 : (problem_158_pre_z rows )) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) (PreH34 : (reset_prefix_state_158 128 seen_l )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_4_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < words_size_pre)) (PreH7 : (0 <= maxu)) (PreH8 : (maxu <= 128)) (PreH9 : (k = 128)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (reset_prefix_state_158 128 seen_l )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_4 := find_max_partial_solve_wit_4_pure -> find_max_partial_solve_wit_4_aux.

Definition find_max_partial_solve_wit_5 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique_v)) (PreH11 : (unique_v <= 128)) (PreH12 : (k = 128)) (PreH13 : (0 <= j)) (PreH14 : (j < len)) (PreH15 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (rows_well_formed_158 rows words_size_pre )) (PreH19 : (problem_158_pre_z rows )) (PreH20 : (best_prefix_state_158 rows i best_idx maxu )) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique_v) ” 
  &&  “ (unique_v <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v ) ”
  &&  (((( &( "seen_arr" ) ) + (ch * sizeof(INT) ) )) # Int  |-> (Znth ch seen_l 0))
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (IntArray.missing_i ( &( "seen_arr" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (unique_v: Z) (len: Z) (i: Z) (best_idx: Z) (maxu: Z) (k: Z) (j: Z) (ch: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique_v)) (PreH13 : (unique_v <= 128)) (PreH14 : (k = 128)) (PreH15 : (0 <= j)) (PreH16 : (j < len)) (PreH17 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH18 : (0 <= ch)) (PreH19 : (ch < 128)) (PreH20 : (rows_well_formed_158 rows words_size_pre )) (PreH21 : (problem_158_pre_z rows )) (PreH22 : (best_prefix_state_158 rows i best_idx maxu )) (PreH23 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth ch seen_l 0) = 0) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique_v) ” 
  &&  “ (unique_v <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique_v ) ”
  &&  (((( &( "seen_arr" ) ) + (ch * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen_arr" ) ) ch 0 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_7_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp_v: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (PreH1 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH2 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (i <> best_idx)) (PreH11 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH12 : (unique = maxu)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp_v: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (len <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (cmp_v <= INT_MAX)) (PreH7 : (words_size_pre <= INT_MAX)) (PreH8 : (maxu >= INT_MIN)) (PreH9 : (unique >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (best_idx >= INT_MIN)) (PreH13 : (cmp_v >= INT_MIN)) (PreH14 : (words_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH18 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH19 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (0 <= i)) (PreH23 : (i < words_size_pre)) (PreH24 : (0 <= best_idx)) (PreH25 : (best_idx < words_size_pre)) (PreH26 : (i <> best_idx)) (PreH27 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH28 : (unique = maxu)) (PreH29 : (rows_well_formed_158 rows words_size_pre )) (PreH30 : (problem_158_pre_z rows )) (PreH31 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_7_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp_v: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (len <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (cmp_v <= INT_MAX)) (PreH7 : (words_size_pre <= INT_MAX)) (PreH8 : (maxu >= INT_MIN)) (PreH9 : (unique >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (best_idx >= INT_MIN)) (PreH13 : (cmp_v >= INT_MIN)) (PreH14 : (words_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH18 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH19 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (0 <= i)) (PreH23 : (i < words_size_pre)) (PreH24 : (0 <= best_idx)) (PreH25 : (best_idx < words_size_pre)) (PreH26 : (i <> best_idx)) (PreH27 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH28 : (unique = maxu)) (PreH29 : (rows_well_formed_158 rows words_size_pre )) (PreH30 : (problem_158_pre_z rows )) (PreH31 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp_v: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (len <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (cmp_v <= INT_MAX)) (PreH7 : (words_size_pre <= INT_MAX)) (PreH8 : (maxu >= INT_MIN)) (PreH9 : (unique >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (best_idx >= INT_MIN)) (PreH13 : (cmp_v >= INT_MIN)) (PreH14 : (words_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH18 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH19 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (0 <= i)) (PreH23 : (i < words_size_pre)) (PreH24 : (0 <= best_idx)) (PreH25 : (best_idx < words_size_pre)) (PreH26 : (i <> best_idx)) (PreH27 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH28 : (unique = maxu)) (PreH29 : (rows_well_formed_158 rows words_size_pre )) (PreH30 : (problem_158_pre_z rows )) (PreH31 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp_v: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (len <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (cmp_v <= INT_MAX)) (PreH7 : (words_size_pre <= INT_MAX)) (PreH8 : (maxu >= INT_MIN)) (PreH9 : (unique >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (best_idx >= INT_MIN)) (PreH13 : (cmp_v >= INT_MIN)) (PreH14 : (words_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH18 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH19 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (0 <= i)) (PreH23 : (i < words_size_pre)) (PreH24 : (0 <= best_idx)) (PreH25 : (best_idx < words_size_pre)) (PreH26 : (i <> best_idx)) (PreH27 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH28 : (unique = maxu)) (PreH29 : (rows_well_formed_158 rows words_size_pre )) (PreH30 : (problem_158_pre_z rows )) (PreH31 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp_v: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (len <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (cmp_v <= INT_MAX)) (PreH7 : (words_size_pre <= INT_MAX)) (PreH8 : (maxu >= INT_MIN)) (PreH9 : (unique >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (best_idx >= INT_MIN)) (PreH13 : (cmp_v >= INT_MIN)) (PreH14 : (words_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH18 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH19 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (0 <= i)) (PreH23 : (i < words_size_pre)) (PreH24 : (0 <= best_idx)) (PreH25 : (best_idx < words_size_pre)) (PreH26 : (i <> best_idx)) (PreH27 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH28 : (unique = maxu)) (PreH29 : (rows_well_formed_158 rows words_size_pre )) (PreH30 : (problem_158_pre_z rows )) (PreH31 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_7_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (best_ptr: Z) (best_idx: Z) (len: Z) (i: Z) (unique: Z) (maxu: Z) (PreH1 : (best_ptr = (Znth (best_idx) ((@nil Z)) (0)))) (PreH2 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (i <> best_idx)) (PreH11 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH12 : (unique = maxu)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (best_ptr = (Znth (best_idx) ((@nil Z)) (0))) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
.

Definition find_max_partial_solve_wit_7 := find_max_partial_solve_wit_7_pure -> find_max_partial_solve_wit_7_aux.

Definition find_max_partial_solve_wit_8 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z)  __default__List_Z (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < words_size_pre)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH8 : (problem_158_spec_z rows best_idx )) ,
  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth best_idx rows __default__List_Z)))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ”
  &&  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (IntArray.full ( &( "seen_arr" ) ) 128 seen_l )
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
Axiom proof_of_find_max_safety_wit_36 : find_max_safety_wit_36.
Axiom proof_of_find_max_safety_wit_37 : find_max_safety_wit_37.
Axiom proof_of_find_max_safety_wit_38 : find_max_safety_wit_38.
Axiom proof_of_find_max_safety_wit_39 : find_max_safety_wit_39.
Axiom proof_of_find_max_safety_wit_40 : find_max_safety_wit_40.
Axiom proof_of_find_max_safety_wit_41 : find_max_safety_wit_41.
Axiom proof_of_find_max_safety_wit_42 : find_max_safety_wit_42.
Axiom proof_of_find_max_safety_wit_43 : find_max_safety_wit_43.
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
Axiom proof_of_find_max_entail_wit_14_1 : find_max_entail_wit_14_1.
Axiom proof_of_find_max_entail_wit_14_2 : find_max_entail_wit_14_2.
Axiom proof_of_find_max_entail_wit_14_3 : find_max_entail_wit_14_3.
Axiom proof_of_find_max_entail_wit_14_4 : find_max_entail_wit_14_4.
Axiom proof_of_find_max_entail_wit_14_5 : find_max_entail_wit_14_5.
Axiom proof_of_find_max_entail_wit_15 : find_max_entail_wit_15.
Axiom proof_of_find_max_entail_wit_16 : find_max_entail_wit_16.
Axiom proof_of_find_max_return_wit_1 : find_max_return_wit_1.
Axiom proof_of_find_max_partial_solve_wit_1 : find_max_partial_solve_wit_1.
Axiom proof_of_find_max_partial_solve_wit_2 : find_max_partial_solve_wit_2.
Axiom proof_of_find_max_partial_solve_wit_3 : find_max_partial_solve_wit_3.
Axiom proof_of_find_max_partial_solve_wit_4_pure : find_max_partial_solve_wit_4_pure.
Axiom proof_of_find_max_partial_solve_wit_4 : find_max_partial_solve_wit_4.
Axiom proof_of_find_max_partial_solve_wit_5 : find_max_partial_solve_wit_5.
Axiom proof_of_find_max_partial_solve_wit_6 : find_max_partial_solve_wit_6.
Axiom proof_of_find_max_partial_solve_wit_7_pure : find_max_partial_solve_wit_7_pure.
Axiom proof_of_find_max_partial_solve_wit_7 : find_max_partial_solve_wit_7.
Axiom proof_of_find_max_partial_solve_wit_8 : find_max_partial_solve_wit_8.

End VC_Correct.
