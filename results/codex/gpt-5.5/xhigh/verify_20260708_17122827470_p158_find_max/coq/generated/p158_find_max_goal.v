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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max_v: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (maxu = 0)) (PreH6 : (unique = 0)) (PreH7 : (cmp = 0)) (PreH8 : (best_idx = 0)) (PreH9 : (cur = 0)) (PreH10 : (i = 0)) (PreH11 : (j = 0)) (PreH12 : (len = 0)) (PreH13 : (ch = 0)) (PreH14 : (reset_prefix_state_158 k (zeros (128)) )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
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
  **  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max_v: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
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
  **  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_14 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max_v: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.full ( &( "seen" ) ) (k + 1 ) (app ((sublist (0) (k) ((zeros (128))))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max_v: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.full ( &( "seen" ) ) (k + 1 ) (app ((sublist (0) (k) ((zeros (128))))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max_v: Z) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (maxu = 0)) (PreH6 : (unique = 0)) (PreH7 : (cmp = 0)) (PreH8 : (best_idx = 0)) (PreH9 : (cur = 0)) (PreH10 : (i = 0)) (PreH11 : (j = 0)) (PreH12 : (k = 128)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 128 (zeros (128)) )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch_v: Z) (len_v: Z) (k_v: Z) (j_v: Z) (cmp_v: Z) (unique_v: Z) (cur_v: Z) (max_v: Z) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l)) = 128)) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_18 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (len_v: Z) (j_v: Z) (cmp_v: Z) (unique_v: Z) (cur_v: Z) (max_v: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : ((Zlength (seen_l)) = 128)) (PreH11 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_19 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (len_v: Z) (j_v: Z) (cmp_v: Z) (unique_v: Z) (cur_v: Z) (max_v: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_20 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (len_v: Z) (j_v: Z) (cmp_v: Z) (unique_v: Z) (cur_v: Z) (max_v: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (len_v: Z) (j_v: Z) (cmp_v: Z) (unique_v: Z) (cur_v: Z) (max_v: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (unique_v: Z) (cmp_v: Z) (j_v: Z) (ch_v: Z) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : ((Zlength (seen_l)) = 128)) (PreH12 : (reset_prefix_state_158 128 seen_l )) (PreH13 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_23 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (j_v: Z) (ch_v: Z) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : ((Zlength (seen_l)) = 128)) (PreH12 : (reset_prefix_state_158 128 seen_l )) (PreH13 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_24 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (ch_v: Z) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : ((Zlength (seen_l)) = 128)) (PreH12 : (reset_prefix_state_158 128 seen_l )) (PreH13 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_25 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (k = 128)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_26 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_27 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
).

Definition find_max_safety_wit_27_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((unique + 1 ) <= INT_MAX) ”
.

Definition find_max_safety_wit_27_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((INT_MIN) <= (unique + 1 )) ”
.

Definition find_max_safety_wit_28 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_29 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_30 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_31 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_32 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (cmp_v: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_33 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (i <> best_idx)) (PreH13 : (unique = maxu)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (k = 128)) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (j = len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_34 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l: (@list Z)) (unique: Z) (ch_v: Z) (j: Z) (len: Z) (k: Z) (cmp_v: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_35 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l: (@list Z)) (unique: Z) (ch_v: Z) (j: Z) (len: Z) (k: Z) (cmp_v: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_36 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_37 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_38 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_39 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (ch_v: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_40 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l: (@list Z)) (unique: Z) (ch_v: Z) (j: Z) (len: Z) (k: Z) (cmp_v: Z) (max_v: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (k = 128)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_41 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l: (@list Z)) (unique: Z) (ch_v: Z) (j: Z) (len: Z) (k: Z) (cmp_v: Z) (max_v: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (k = 128)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_42 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l: (@list Z)) (unique: Z) (ch_v: Z) (j: Z) (len: Z) (k: Z) (cmp_v: Z) (max_v: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_43 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l: (@list Z)) (unique: Z) (ch_v: Z) (j: Z) (len: Z) (k: Z) (cmp_v: Z) (max_v: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_entail_wit_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
|--
  “ (0 < words_size_pre) ” 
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
  &&  “ (0 = 0) ” 
  &&  “ (reset_prefix_state_158 0 (zeros (128)) ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 0 (sublist (0) (0) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 (zeros (128)) ) ” 
  &&  “ ((sublist (0) (0) ((zeros (128)))) = (@nil Z)) ”
  &&  emp
).

Definition find_max_entail_wit_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 (zeros (128)) ) ”
.

Definition find_max_entail_wit_1_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  TT && emp 
|--
  “ ((sublist (0) (0) ((zeros (128)))) = (@nil Z)) ”
.

Definition find_max_entail_wit_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.full ( &( "seen" ) ) (k + 1 ) (app ((sublist (0) (k) ((zeros (128))))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) (zeros (128)) ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) (k + 1 ) (sublist (0) ((k + 1 )) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (zeros (128)) ) ” 
  &&  “ ((app ((sublist (0) (k) ((zeros (128))))) ((cons (0) ((@nil Z))))) = (sublist (0) ((k + 1 )) ((zeros (128))))) ”
  &&  emp
).

Definition find_max_entail_wit_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (zeros (128)) ) ”
.

Definition find_max_entail_wit_2_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (k) ((zeros (128))))) ((cons (0) ((@nil Z))))) = (sublist (0) ((k + 1 )) ((zeros (128))))) ”
.

Definition find_max_entail_wit_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
|--
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (reset_prefix_state_158 128 (zeros (128)) ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
|--
  “ (reset_prefix_state_158 128 (zeros (128)) ) ” 
  &&  “ (k = 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
).

Definition find_max_entail_wit_3_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
|--
  “ (reset_prefix_state_158 128 (zeros (128)) ) ”
.

Definition find_max_entail_wit_3_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
|--
  “ (k = 128) ”
.

Definition find_max_entail_wit_3_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
|--
  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
.

Definition find_max_entail_wit_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (maxu = 0)) (PreH6 : (unique = 0)) (PreH7 : (cmp = 0)) (PreH8 : (best_idx = 0)) (PreH9 : (cur = 0)) (PreH10 : (i = 0)) (PreH11 : (j = 0)) (PreH12 : (k = 128)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 128 (zeros (128)) )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (maxu = 0)) (PreH6 : (unique = 0)) (PreH7 : (cmp = 0)) (PreH8 : (best_idx = 0)) (PreH9 : (cur = 0)) (PreH10 : (i = 0)) (PreH11 : (j = 0)) (PreH12 : (k = 128)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 128 (zeros (128)) )) ,
  TT && emp 
|--
  “ ((Zlength ((zeros (128)))) = 128) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
  &&  emp
).

Definition find_max_entail_wit_4_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (maxu = 0)) (PreH6 : (unique = 0)) (PreH7 : (cmp = 0)) (PreH8 : (best_idx = 0)) (PreH9 : (cur = 0)) (PreH10 : (i = 0)) (PreH11 : (j = 0)) (PreH12 : (k = 128)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 128 (zeros (128)) )) ,
  TT && emp 
|--
  “ ((Zlength ((zeros (128)))) = 128) ”
.

Definition find_max_entail_wit_4_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (maxu: Z) (unique: Z) (cmp: Z) (best_idx: Z) (cur: Z) (i: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (maxu = 0)) (PreH6 : (unique = 0)) (PreH7 : (cmp = 0)) (PreH8 : (best_idx = 0)) (PreH9 : (cur = 0)) (PreH10 : (i = 0)) (PreH11 : (j = 0)) (PreH12 : (k = 128)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 128 (zeros (128)) )) ,
  TT && emp 
|--
  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
.

Definition find_max_entail_wit_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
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
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen_l_2 ) ”
  &&  emp
).

Definition find_max_entail_wit_5_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen_l_2 ) ”
.

Definition find_max_entail_wit_6 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l_2)) )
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
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ” 
  &&  “ ((Zlength ((replace_Znth (k) (0) (seen_l_2)))) = 128) ”
  &&  emp
).

Definition find_max_entail_wit_6_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
.

Definition find_max_entail_wit_6_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ ((Zlength ((replace_Znth (k) (0) (seen_l_2)))) = 128) ”
.

Definition find_max_entail_wit_7 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (row_ptr: Z)  (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= k)) (PreH11 : (k <= 128)) (PreH12 : ((Zlength (seen_l_2)) = 128)) (PreH13 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_7_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= k)) (PreH11 : (k <= 128)) (PreH12 : ((Zlength (seen_l_2)) = 128)) (PreH13 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_entail_wit_7_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= k)) (PreH11 : (k <= 128)) (PreH12 : ((Zlength (seen_l_2)) = 128)) (PreH13 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_7_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= k)) (PreH11 : (k <= 128)) (PreH12 : ((Zlength (seen_l_2)) = 128)) (PreH13 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (reset_prefix_state_158 128 seen_l_2 ) ”
.

Definition find_max_entail_wit_7_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (0 <= k)) (PreH11 : (k <= 128)) (PreH12 : ((Zlength (seen_l_2)) = 128)) (PreH13 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_entail_wit_8 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (k = 128)) (PreH9 : ((Zlength (seen_l_2)) = 128)) (PreH10 : (reset_prefix_state_158 128 seen_l_2 )) (PreH11 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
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
  &&  “ (k = 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (k = 128)) (PreH10 : ((Zlength (seen_l_2)) = 128)) (PreH11 : (reset_prefix_state_158 128 seen_l_2 )) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition find_max_entail_wit_8_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (k = 128)) (PreH10 : ((Zlength (seen_l_2)) = 128)) (PreH11 : (reset_prefix_state_158 128 seen_l_2 )) (PreH12 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition find_max_entail_wit_9 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 128 seen_l_2 )) (PreH13 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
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
  &&  “ (k = 128) ” 
  &&  “ (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l 0 ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 128 seen_l_2 )) (PreH13 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l_2 0 ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition find_max_entail_wit_9_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 128 seen_l_2 )) (PreH13 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l_2 0 ) ”
.

Definition find_max_entail_wit_9_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 128 seen_l_2 )) (PreH13 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition find_max_entail_wit_9_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : ((Zlength (seen_l_2)) = 128)) (PreH12 : (reset_prefix_state_158 128 seen_l_2 )) (PreH13 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition find_max_entail_wit_10 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (j < len)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (k = 128)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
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
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ”
  &&  emp
).

Definition find_max_entail_wit_10_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
.

Definition find_max_entail_wit_10_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ”
.

Definition find_max_entail_wit_10_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ”
.

Definition find_max_entail_wit_11_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l_2)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l (unique + 1 ) ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ” 
  &&  “ (len < INT_MAX) ”
  &&  emp
).

Definition find_max_entail_wit_11_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ”
.

Definition find_max_entail_wit_11_1_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (len < INT_MAX) ”
.

Definition find_max_entail_wit_11_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l unique ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ” 
  &&  “ (len < INT_MAX) ”
  &&  emp
).

Definition find_max_entail_wit_11_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
.

Definition find_max_entail_wit_11_2_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (len < INT_MAX) ”
.

Definition find_max_entail_wit_12 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i <> best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (best_ptr: Z)  (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (j = len) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique ) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i <> best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (k = 128)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= j)) (PreH18 : (j <= len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (best_ptr: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (j = len) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique ) ”
  &&  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
).

Definition find_max_entail_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_ptr: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (unique = maxu)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (j = len)) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH17 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (j = len) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique ) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_entail_wit_14_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= len)) (PreH16 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (k = 128)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_1_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (k = 128)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_1_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (k = 128)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
.

Definition find_max_entail_wit_14_1_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (k = 128)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_2_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_2_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ”
.

Definition find_max_entail_wit_14_2_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_3_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_3_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_14_3_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (k = 128)) (PreH17 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (j = len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l_2 unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (k = 128)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= len)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_4_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_4_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_14_4_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (k = 128)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= j)) (PreH18 : (j <= len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_5_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (k = 128)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= j)) (PreH18 : (j <= len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_5_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (k = 128)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= j)) (PreH18 : (j <= len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_14_5_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (seen_l_2: (@list Z)) (unique: Z) (j: Z) (len: Z) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (k = 128)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= j)) (PreH18 : (j <= len)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_15 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (i = words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (problem_158_spec_z rows best_idx ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= best_idx) ”
  &&  emp
).

Definition find_max_entail_wit_15_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (problem_158_spec_z rows best_idx ) ”
.

Definition find_max_entail_wit_15_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
.

Definition find_max_entail_wit_15_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (best_idx < words_size_pre) ”
.

Definition find_max_entail_wit_15_split_goal_4 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : ((Zlength (seen_l_2)) = 128)) ,
  TT && emp 
|--
  “ (0 <= best_idx) ”
.

Definition find_max_entail_wit_16 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (i = words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH9 : (problem_158_spec_z rows best_idx )) (PreH10 : ((Zlength (seen_l_2)) = 128)) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (row_ptr: Z)  (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (i = words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ” 
  &&  “ ((Zlength (seen_l)) = 128) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (i = words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH10 : (problem_158_spec_z rows best_idx )) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_16_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (i = words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH10 : (problem_158_spec_z rows best_idx )) (PreH11 : ((Zlength (seen_l_2)) = 128)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
.

Definition find_max_entail_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (i = words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) (PreH9 : (problem_158_spec_z rows best_idx )) (PreH10 : ((Zlength (seen_l_2)) = 128)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (problem_158_spec_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_return_wit_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (best_idx_2: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= best_idx_2)) (PreH6 : (best_idx_2 < words_size_pre)) (PreH7 : (problem_158_spec_z rows best_idx_2 )) ,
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (reset_prefix_state_158 k (zeros (128)) )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
|--
  “ (k < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (reset_prefix_state_158 k (zeros (128)) ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) k (sublist (0) (k) ((zeros (128)))) )
.

Definition find_max_partial_solve_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : ((Zlength (seen_l)) = 128)) (PreH12 : (reset_prefix_state_158 k seen_l )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (k < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) k 0 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_4_pure := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max_v: Z) (unique_v: Z) (cmp_v: Z) (j_v: Z) (len_v: Z) (ch_v: Z) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (k = 128)) (PreH9 : ((Zlength (seen_l)) = 128)) (PreH10 : (reset_prefix_state_158 128 seen_l )) (PreH11 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max_v)
  **  ((( &( "unique" ) )) # Int  |-> unique_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_4_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (k = 128)) (PreH9 : ((Zlength (seen_l)) = 128)) (PreH10 : (reset_prefix_state_158 128 seen_l )) (PreH11 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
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
  &&  “ (k = 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_partial_solve_wit_4 := find_max_partial_solve_wit_4_pure -> find_max_partial_solve_wit_4_aux.

Definition find_max_partial_solve_wit_5 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : (k = 128)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (0 <= ch)) (PreH13 : (ch < 128)) (PreH14 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |-> (Znth ch seen_l 0))
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition find_max_partial_solve_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (k: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (cur: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (k = 128)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Znth ch seen_l 0) = 0) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition find_max_partial_solve_wit_7_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cmp_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (unique = maxu)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (j = len)) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH17 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cmp_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (PreH1 : (ch_v <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (cmp_v <= INT_MAX)) (PreH6 : (maxu <= INT_MAX)) (PreH7 : (unique <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (ch_v >= INT_MIN)) (PreH12 : (j >= INT_MIN)) (PreH13 : (len >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (cmp_v >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (unique >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH23 : (0 < words_size_pre)) (PreH24 : (words_size_pre <= 100)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (0 <= i)) (PreH28 : (i < words_size_pre)) (PreH29 : (0 <= best_idx)) (PreH30 : (best_idx < words_size_pre)) (PreH31 : (i <> best_idx)) (PreH32 : (unique = maxu)) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) (PreH34 : (k = 128)) (PreH35 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH36 : (j = len)) (PreH37 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH38 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH39 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH40 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_7_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cmp_v: Z) (ch_v: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (PreH1 : (ch_v <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (cmp_v <= INT_MAX)) (PreH6 : (maxu <= INT_MAX)) (PreH7 : (unique <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (ch_v >= INT_MIN)) (PreH12 : (j >= INT_MIN)) (PreH13 : (len >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (cmp_v >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (unique >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH23 : (0 < words_size_pre)) (PreH24 : (words_size_pre <= 100)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (0 <= i)) (PreH28 : (i < words_size_pre)) (PreH29 : (0 <= best_idx)) (PreH30 : (best_idx < words_size_pre)) (PreH31 : (i <> best_idx)) (PreH32 : (unique = maxu)) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) (PreH34 : (k = 128)) (PreH35 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH36 : (j = len)) (PreH37 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH38 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH39 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH40 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_7_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (k: Z) (len: Z) (j: Z) (max: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (unique = maxu)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (k = 128)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (j = len)) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH17 : ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (k = 128) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (j = len) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen_l unique ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> max)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_partial_solve_wit_7 := find_max_partial_solve_wit_7_pure -> find_max_partial_solve_wit_7_aux.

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
Axiom proof_of_find_max_entail_wit_10 : find_max_entail_wit_10.
Axiom proof_of_find_max_entail_wit_11_1 : find_max_entail_wit_11_1.
Axiom proof_of_find_max_entail_wit_11_2 : find_max_entail_wit_11_2.
Axiom proof_of_find_max_entail_wit_12 : find_max_entail_wit_12.
Axiom proof_of_find_max_entail_wit_13 : find_max_entail_wit_13.
Axiom proof_of_find_max_entail_wit_14_1 : find_max_entail_wit_14_1.
Axiom proof_of_find_max_entail_wit_14_2 : find_max_entail_wit_14_2.
Axiom proof_of_find_max_entail_wit_14_3 : find_max_entail_wit_14_3.
Axiom proof_of_find_max_entail_wit_14_4 : find_max_entail_wit_14_4.
Axiom proof_of_find_max_entail_wit_14_5 : find_max_entail_wit_14_5.
Axiom proof_of_find_max_entail_wit_15 : find_max_entail_wit_15.
Axiom proof_of_find_max_entail_wit_16 : find_max_entail_wit_16.
Axiom proof_of_find_max_entail_wit_17 : find_max_entail_wit_17.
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

End VC_Correct.
