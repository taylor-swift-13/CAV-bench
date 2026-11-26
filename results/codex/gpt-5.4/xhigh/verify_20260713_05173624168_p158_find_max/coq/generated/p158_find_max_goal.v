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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max0: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (k <= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (cur = 0)) (PreH8 : (maxu = 0)) (PreH9 : (unique = 0)) (PreH10 : (cmp = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) (PreH13 : (j = 0)) (PreH14 : (len = 0)) (PreH15 : (ch = 0)) (PreH16 : (reset_prefix_state_158 k seen0 )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max0: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0 )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_14 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max0: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen0)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max0: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen0)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max0: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0 )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (cur0: Z) (max0: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (k = 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0 )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_18 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (cur0: Z) (max0: Z) (i: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= maxu)) (PreH8 : (maxu <= 128)) (PreH9 : (0 <= unique0)) (PreH10 : (unique0 <= 128)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 k seen0 )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_19 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (cur0: Z) (max0: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 k seen0 )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_20 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (cur0: Z) (max0: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 k seen0 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen0)) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_21 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (cur0: Z) (max0: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 k seen0 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen0)) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_22 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (j0: Z) (ch0: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique0)) (PreH12 : (unique0 <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0 )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_23 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (j0: Z) (ch0: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique0)) (PreH12 : (unique0 <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0 )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_24 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (ch0: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique0)) (PreH12 : (unique0 <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0 )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_25 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (0 <= j)) (PreH10 : (j < len)) (PreH11 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH12 : (0 <= ch)) (PreH13 : (ch < 128)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen0 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_26 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen0 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_27 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen0)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
.

Definition find_max_safety_wit_28 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen0)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_29 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen0)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_30 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen0)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_31 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen0 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_32 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen0 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_33 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (i <> best_idx)) (PreH13 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (unique = maxu)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_34 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (ch0: Z) (cmp0: Z) (row_ptr: Z) (i: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_35 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (ch0: Z) (cmp0: Z) (row_ptr: Z) (i: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_36 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = maxu)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_37 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = maxu)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_38 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = maxu)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_39 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = maxu)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_40 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (ch0: Z) (cmp0: Z) (row_ptr: Z) (max0: Z) (i: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_41 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (ch0: Z) (cmp0: Z) (row_ptr: Z) (max0: Z) (i: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_42 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (ch0: Z) (cmp0: Z) (row_ptr: Z) (max0: Z) (i: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= len)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_43 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (ch0: Z) (cmp0: Z) (row_ptr: Z) (max0: Z) (i: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= len)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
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
  EX (seen0: (@list Z)) ,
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
  &&  “ (0 = 0) ” 
  &&  “ (reset_prefix_state_158 0 seen0 ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (IntArray.undef_full ( &( "seen" ) ) 128 )
|--
  EX (seen0: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (reset_prefix_state_158 0 seen0 ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen0 )
).

Definition find_max_entail_wit_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0_2 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen0_2)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen0: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (cur = 0) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen0 ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen0_2)) ) ”
  &&  emp
).

Definition find_max_entail_wit_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen0_2)) ) ”
.

Definition find_max_entail_wit_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0_2 )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
  &&  emp
).

Definition find_max_entail_wit_3_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ”
.

Definition find_max_entail_wit_3_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0_2 )) ,
  TT && emp 
|--
  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
.

Definition find_max_entail_wit_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (k = 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique0) ” 
  &&  “ (unique0 <= 128) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 0 seen0 ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (k = 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen0_2 ) ”
  &&  emp
).

Definition find_max_entail_wit_4_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (k = 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen0_2 ) ”
.

Definition find_max_entail_wit_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 k seen0_2 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen0_2)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique0) ” 
  &&  “ (unique0 <= 128) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen0 ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 k seen0_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen0_2)) ) ”
  &&  emp
).

Definition find_max_entail_wit_5_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 k seen0_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen0_2)) ) ”
.

Definition find_max_entail_wit_6 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 k seen0_2 )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (row_ptr: Z)  (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique0) ” 
  &&  “ (unique0 <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique0)) (PreH14 : (unique0 <= 128)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen0_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_6_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique0)) (PreH14 : (unique0 <= 128)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen0_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ”
.

Definition find_max_entail_wit_6_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique0)) (PreH14 : (unique0 <= 128)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen0_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition find_max_entail_wit_7 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= maxu)) (PreH8 : (maxu <= 128)) (PreH9 : (0 <= unique0)) (PreH10 : (unique0 <= 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (reset_prefix_state_158 128 seen0_2 )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique0) ” 
  &&  “ (unique0 <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (reset_prefix_state_158 128 seen0_2 )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition find_max_entail_wit_7_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (reset_prefix_state_158 128 seen0_2 )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition find_max_entail_wit_8 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique0)) (PreH12 : (unique0 <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen0 0 ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique0)) (PreH12 : (unique0 <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen0_2 0 ) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition find_max_entail_wit_8_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique0)) (PreH12 : (unique0 <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen0_2 0 ) ”
.

Definition find_max_entail_wit_8_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique0)) (PreH12 : (unique0 <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition find_max_entail_wit_9 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (j < len)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (0 <= j)) (PreH10 : (j <= len)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
  &&  emp
).

Definition find_max_entail_wit_9_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ”
.

Definition find_max_entail_wit_9_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ”
.

Definition find_max_entail_wit_9_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
.

Definition find_max_entail_wit_10_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen0_2)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= (unique + 1 )) ” 
  &&  “ ((unique + 1 ) <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen0 (unique + 1 ) ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen0_2)) (unique + 1 ) ) ” 
  &&  “ ((unique + 1 ) <= 128) ”
  &&  emp
).

Definition find_max_entail_wit_10_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen0_2)) (unique + 1 ) ) ”
.

Definition find_max_entail_wit_10_1_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ ((unique + 1 ) <= 128) ”
.

Definition find_max_entail_wit_10_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen0 unique ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen0_2 unique ) ”
  &&  emp
).

Definition find_max_entail_wit_10_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen0_2 unique ) ”
.

Definition find_max_entail_wit_11 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (cmp0: Z) (row_ptr: Z) (i: Z) (PreH1 : (i <> best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= len)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (best_ptr: Z)  (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique ) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full best_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (cmp0: Z) (row_ptr: Z) (i: Z) (PreH1 : (j <= INT_MAX)) (PreH2 : (cmp0 <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (cmp0 >= INT_MIN)) (PreH5 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (i <> best_idx)) (PreH7 : (unique = maxu)) (PreH8 : (unique <= maxu)) (PreH9 : (j >= len)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (0 <= i)) (PreH15 : (i < words_size_pre)) (PreH16 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (0 <= j)) (PreH18 : (j <= len)) (PreH19 : (0 <= maxu)) (PreH20 : (maxu <= 128)) (PreH21 : (0 <= unique)) (PreH22 : (unique <= 128)) (PreH23 : (best_prefix_state_158 rows i best_idx maxu )) (PreH24 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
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
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0_2 unique ) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (CharArray.full best_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_12 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (unique = maxu)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0_2 unique )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full best_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z))  (cmp0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (i <> best_idx)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (unique = maxu)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0_2 unique )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (CharArray.full best_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
|--
  EX (cmp0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0_2 unique ) ”
  &&  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
).

Definition find_max_entail_wit_13_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z))  (k: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
  &&  ((( &( "k" ) )) # Int  |-> 128)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_1_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ”
.

Definition find_max_entail_wit_13_1_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
.

Definition find_max_entail_wit_13_1_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  ((( &( "k" ) )) # Int  |-> 128)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_13_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = maxu)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0_2 unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z))  (k: Z)  (j0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = maxu)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0_2 unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  EX (j0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0_2 ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> 128)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = maxu)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0_2 unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z))  (k: Z)  (j0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (row_ptr: Z) (best_ptr: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = maxu)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0_2 unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  EX (j0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0_2 ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> 128)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z))  (k: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= len)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  ((( &( "k" ) )) # Int  |-> 128)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_4_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= len)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ”
.

Definition find_max_entail_wit_13_4_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= len)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_13_4_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= len)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  ((( &( "k" ) )) # Int  |-> 128)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_13_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= len)) (PreH14 : (0 <= maxu)) (PreH15 : (maxu <= 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (best_prefix_state_158 rows i best_idx maxu )) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (seen0: (@list Z))  (k: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  ((( &( "k" ) )) # Int  |-> 128)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_5_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (reset_prefix_state_158 128 seen0_2 ) ”
.

Definition find_max_entail_wit_13_5_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_13_5_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (unique: Z) (maxu: Z) (j: Z) (len: Z) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0_2 unique )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  ((( &( "k" ) )) # Int  |-> 128)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (k = 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0_2 )
|--
  EX (row_ptr: Z)  (seen0: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique0) ” 
  &&  “ (unique0 <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  ((( &( "i" ) )) # Int  |-> words_size_pre)
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0_2: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (k = 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 128 seen0_2 )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (i = words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique0) ” 
  &&  “ (unique0 <= 128) ” 
  &&  “ (k = 128) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0_2 ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition find_max_return_wit_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr_2: Z) (unique0: Z) (maxu: Z) (k: Z) (best_idx_2: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= words_size_pre)) (PreH6 : (0 <= maxu)) (PreH7 : (maxu <= 128)) (PreH8 : (0 <= unique0)) (PreH9 : (unique0 <= 128)) (PreH10 : (k = 128)) (PreH11 : (best_prefix_state_158 rows words_size_pre best_idx_2 maxu )) (PreH12 : (reset_prefix_state_158 128 seen0 )) ,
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr_2: Z) (unique0: Z) (maxu: Z) (k: Z) (best_idx_2: Z) (PreH1 : (0 <= (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= words_size_pre)) (PreH7 : (0 <= maxu)) (PreH8 : (maxu <= 128)) (PreH9 : (0 <= unique0)) (PreH10 : (unique0 <= 128)) (PreH11 : (k = 128)) (PreH12 : (best_prefix_state_158 rows words_size_pre best_idx_2 maxu )) (PreH13 : (reset_prefix_state_158 128 seen0 )) ,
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (cur = 0)) (PreH9 : (maxu = 0)) (PreH10 : (unique = 0)) (PreH11 : (cmp = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) (PreH14 : (j = 0)) (PreH15 : (len = 0)) (PreH16 : (ch = 0)) (PreH17 : (reset_prefix_state_158 k seen0 )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (k < 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (cur = 0) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (reset_prefix_state_158 k seen0 ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) k 0 128 seen0 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (best_idx: Z) (k: Z) (maxu: Z) (unique0: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= maxu)) (PreH9 : (maxu <= 128)) (PreH10 : (0 <= unique0)) (PreH11 : (unique0 <= 128)) (PreH12 : (0 <= k)) (PreH13 : (k <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (reset_prefix_state_158 k seen0 )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (k < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique0) ” 
  &&  “ (unique0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 k seen0 ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) k 0 128 seen0 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_4_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= maxu)) (PreH8 : (maxu <= 128)) (PreH9 : (0 <= unique0)) (PreH10 : (unique0 <= 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (reset_prefix_state_158 128 seen0 )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (unique0 <= INT_MAX)) (PreH4 : (ch0 <= INT_MAX)) (PreH5 : (len0 <= INT_MAX)) (PreH6 : (j0 <= INT_MAX)) (PreH7 : (cmp0 <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (words_size_pre <= INT_MAX)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (maxu >= INT_MIN)) (PreH12 : (unique0 >= INT_MIN)) (PreH13 : (ch0 >= INT_MIN)) (PreH14 : (len0 >= INT_MIN)) (PreH15 : (j0 >= INT_MIN)) (PreH16 : (cmp0 >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (words_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (rows_well_formed_158 rows words_size_pre )) (PreH23 : (problem_158_pre_z rows )) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (0 <= maxu)) (PreH27 : (maxu <= 128)) (PreH28 : (0 <= unique0)) (PreH29 : (unique0 <= 128)) (PreH30 : (best_prefix_state_158 rows i best_idx maxu )) (PreH31 : (reset_prefix_state_158 128 seen0 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_4_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (unique0 <= INT_MAX)) (PreH4 : (ch0 <= INT_MAX)) (PreH5 : (len0 <= INT_MAX)) (PreH6 : (j0 <= INT_MAX)) (PreH7 : (cmp0 <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (words_size_pre <= INT_MAX)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (maxu >= INT_MIN)) (PreH12 : (unique0 >= INT_MIN)) (PreH13 : (ch0 >= INT_MIN)) (PreH14 : (len0 >= INT_MIN)) (PreH15 : (j0 >= INT_MIN)) (PreH16 : (cmp0 >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (words_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (rows_well_formed_158 rows words_size_pre )) (PreH23 : (problem_158_pre_z rows )) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (0 <= maxu)) (PreH27 : (maxu <= 128)) (PreH28 : (0 <= unique0)) (PreH29 : (unique0 <= 128)) (PreH30 : (best_prefix_state_158 rows i best_idx maxu )) (PreH31 : (reset_prefix_state_158 128 seen0 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_4_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (max0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (unique0 <= INT_MAX)) (PreH4 : (ch0 <= INT_MAX)) (PreH5 : (len0 <= INT_MAX)) (PreH6 : (j0 <= INT_MAX)) (PreH7 : (cmp0 <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (words_size_pre <= INT_MAX)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (maxu >= INT_MIN)) (PreH12 : (unique0 >= INT_MIN)) (PreH13 : (ch0 >= INT_MIN)) (PreH14 : (len0 >= INT_MIN)) (PreH15 : (j0 >= INT_MIN)) (PreH16 : (cmp0 >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (words_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (rows_well_formed_158 rows words_size_pre )) (PreH23 : (problem_158_pre_z rows )) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (0 <= maxu)) (PreH27 : (maxu <= 128)) (PreH28 : (0 <= unique0)) (PreH29 : (unique0 <= 128)) (PreH30 : (best_prefix_state_158 rows i best_idx maxu )) (PreH31 : (reset_prefix_state_158 128 seen0 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_4_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (unique0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= maxu)) (PreH8 : (maxu <= 128)) (PreH9 : (0 <= unique0)) (PreH10 : (unique0 <= 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (reset_prefix_state_158 128 seen0 )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique0) ” 
  &&  “ (unique0 <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen0 ) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
.

Definition find_max_partial_solve_wit_4 := find_max_partial_solve_wit_4_pure -> find_max_partial_solve_wit_4_aux.

Definition find_max_partial_solve_wit_5 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (0 <= j)) (PreH9 : (j < len)) (PreH10 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH11 : (0 <= ch)) (PreH12 : (ch < 128)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |-> (Znth ch seen0 0))
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen0 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (unique: Z) (best_idx: Z) (PreH1 : ((Znth ch seen0 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (0 <= maxu)) (PreH16 : (maxu <= 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (best_prefix_state_158 rows i best_idx maxu )) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen0 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth ch seen0 0) = 0) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen0 unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen0 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_7_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp0: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (unique = maxu)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp0: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (ch0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (best_idx <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (words_size_pre <= INT_MAX)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (unique >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (cmp0 >= INT_MIN)) (PreH14 : (best_idx >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (words_size_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH18 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH19 : (0 < words_size_pre)) (PreH20 : (words_size_pre <= 100)) (PreH21 : (rows_well_formed_158 rows words_size_pre )) (PreH22 : (problem_158_pre_z rows )) (PreH23 : (0 <= i)) (PreH24 : (i < words_size_pre)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < words_size_pre)) (PreH27 : (i <> best_idx)) (PreH28 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH29 : (unique = maxu)) (PreH30 : (best_prefix_state_158 rows i best_idx maxu )) (PreH31 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_7_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp0: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (ch0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (best_idx <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (words_size_pre <= INT_MAX)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (unique >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (cmp0 >= INT_MIN)) (PreH14 : (best_idx >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (words_size_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH18 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH19 : (0 < words_size_pre)) (PreH20 : (words_size_pre <= 100)) (PreH21 : (rows_well_formed_158 rows words_size_pre )) (PreH22 : (problem_158_pre_z rows )) (PreH23 : (0 <= i)) (PreH24 : (i < words_size_pre)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < words_size_pre)) (PreH27 : (i <> best_idx)) (PreH28 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH29 : (unique = maxu)) (PreH30 : (best_prefix_state_158 rows i best_idx maxu )) (PreH31 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp0: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (ch0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (best_idx <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (words_size_pre <= INT_MAX)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (unique >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (cmp0 >= INT_MIN)) (PreH14 : (best_idx >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (words_size_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH18 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH19 : (0 < words_size_pre)) (PreH20 : (words_size_pre <= 100)) (PreH21 : (rows_well_formed_158 rows words_size_pre )) (PreH22 : (problem_158_pre_z rows )) (PreH23 : (0 <= i)) (PreH24 : (i < words_size_pre)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < words_size_pre)) (PreH27 : (i <> best_idx)) (PreH28 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH29 : (unique = maxu)) (PreH30 : (best_prefix_state_158 rows i best_idx maxu )) (PreH31 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp0: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (ch0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (best_idx <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (words_size_pre <= INT_MAX)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (unique >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (cmp0 >= INT_MIN)) (PreH14 : (best_idx >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (words_size_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH18 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH19 : (0 < words_size_pre)) (PreH20 : (words_size_pre <= 100)) (PreH21 : (rows_well_formed_158 rows words_size_pre )) (PreH22 : (problem_158_pre_z rows )) (PreH23 : (0 <= i)) (PreH24 : (i < words_size_pre)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < words_size_pre)) (PreH27 : (i <> best_idx)) (PreH28 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH29 : (unique = maxu)) (PreH30 : (best_prefix_state_158 rows i best_idx maxu )) (PreH31 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (cmp0: Z) (ch0: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (ch0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (best_idx <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (words_size_pre <= INT_MAX)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (unique >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (cmp0 >= INT_MIN)) (PreH14 : (best_idx >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (words_size_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH18 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH19 : (0 < words_size_pre)) (PreH20 : (words_size_pre <= 100)) (PreH21 : (rows_well_formed_158 rows words_size_pre )) (PreH22 : (problem_158_pre_z rows )) (PreH23 : (0 <= i)) (PreH24 : (i < words_size_pre)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < words_size_pre)) (PreH27 : (i <> best_idx)) (PreH28 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH29 : (unique = maxu)) (PreH30 : (best_prefix_state_158 rows i best_idx maxu )) (PreH31 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_7_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen0: (@list Z)) (row_ptr: Z) (best_ptr: Z) (i: Z) (best_idx: Z) (len: Z) (unique: Z) (maxu: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (unique = maxu)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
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
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) len seen0 unique ) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen0 )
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
Axiom proof_of_find_max_entail_wit_10_1 : find_max_entail_wit_10_1.
Axiom proof_of_find_max_entail_wit_10_2 : find_max_entail_wit_10_2.
Axiom proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Axiom proof_of_find_max_entail_wit_12 : find_max_entail_wit_12.
Axiom proof_of_find_max_entail_wit_13_1 : find_max_entail_wit_13_1.
Axiom proof_of_find_max_entail_wit_13_2 : find_max_entail_wit_13_2.
Axiom proof_of_find_max_entail_wit_13_3 : find_max_entail_wit_13_3.
Axiom proof_of_find_max_entail_wit_13_4 : find_max_entail_wit_13_4.
Axiom proof_of_find_max_entail_wit_13_5 : find_max_entail_wit_13_5.
Axiom proof_of_find_max_entail_wit_14 : find_max_entail_wit_14.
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
