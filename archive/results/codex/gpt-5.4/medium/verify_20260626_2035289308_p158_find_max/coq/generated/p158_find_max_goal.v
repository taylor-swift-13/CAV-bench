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
Require Import SimpleC.EE.CAV.verify_20260626_2035289308_p158_find_max.string_lib.
Require Import SimpleC.EE.CAV.verify_20260626_2035289308_p158_find_max.p158_find_max_case.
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
Require Import string_strategy_goal.
Require Import string_strategy_proof.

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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (best_idx = 0)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (cur = 0)) (PreH10 : (i = 0)) (PreH11 : (j = 0)) (PreH12 : (len = 0)) (PreH13 : (ch = 0)) (PreH14 : (0 <= k)) (PreH15 : (k <= 128)) (PreH16 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_14 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (k: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : ((Zlength (seen_l)) = 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_18 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (k: Z) (i: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k <= 128)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_19 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (k: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_20 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (k: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_21 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (k: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_22 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : ((Zlength ((zeros (128)))) = 128)) (PreH11 : (maxu <= 128)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_23 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (j0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : ((Zlength ((zeros (128)))) = 128)) (PreH11 : (maxu <= 128)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_24 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : ((Zlength ((zeros (128)))) = 128)) (PreH11 : (maxu <= 128)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_25 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (cur <> 0)) (PreH9 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH10 : (0 <= j)) (PreH11 : (j < len)) (PreH12 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH13 : (0 <= ch)) (PreH14 : (ch < 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_26 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_27 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
).

Definition find_max_safety_wit_27_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((unique + 1 ) <= INT_MAX) ”
.

Definition find_max_safety_wit_27_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((INT_MIN) <= (unique + 1 )) ”
.

Definition find_max_safety_wit_28 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_29 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_30 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_31 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_32 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_33 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_34 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_35 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_36 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) cmp )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_37 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) cmp )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_38 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_39 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_40 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_41 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_42 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_43 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_entail_wit_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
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
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (best_prefix_state_158 rows 0 0 0 ) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  (IntArray.undef_full ( &( "seen" ) ) 128 )
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (best_prefix_state_158 rows 0 0 0 ) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
).

Definition find_max_entail_wit_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l_2)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
  &&  emp
).

Definition find_max_entail_wit_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
.

Definition find_max_entail_wit_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z))  (max0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
  &&  ((( &( "max" ) )) # Ptr  |-> max0)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  EX (max0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
  &&  ((( &( "max" ) )) # Ptr  |-> max0)
).

Definition find_max_entail_wit_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : ((Zlength (seen_l_2)) = 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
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
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : ((Zlength (seen_l_2)) = 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen_l_2 ) ”
  &&  emp
).

Definition find_max_entail_wit_4_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (k: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : ((Zlength (seen_l_2)) = 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen_l_2 ) ”
.

Definition find_max_entail_wit_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (reset_prefix_state_158 k seen_l_2 )) ,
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
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
  &&  emp
).

Definition find_max_entail_wit_5_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
.

Definition find_max_entail_wit_6 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= k)) (PreH10 : (k <= 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (reset_prefix_state_158 k seen_l )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ ((Zlength ((zeros (128)))) = 128) ” 
  &&  “ (maxu <= 128) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (maxu <= 128) ” 
  &&  “ ((Zlength ((zeros (128)))) = 128) ” 
  &&  “ (row_ptr = row_ptr_2) ” 
  &&  “ (seen_l = (zeros (128))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
).

Definition find_max_entail_wit_6_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (maxu <= 128) ”
.

Definition find_max_entail_wit_6_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((Zlength ((zeros (128)))) = 128) ”
.

Definition find_max_entail_wit_6_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition find_max_entail_wit_6_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (seen_l = (zeros (128))) ”
.

Definition find_max_entail_wit_6_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (k >= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= k)) (PreH12 : (k <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
.

Definition find_max_entail_wit_7 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : ((Zlength ((zeros (128)))) = 128)) (PreH11 : (maxu <= 128)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  EX (seen_l: (@list Z))  (k0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (retval = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l 0 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k0)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : ((Zlength ((zeros (128)))) = 128)) (PreH11 : (maxu <= 128)) ,
  TT && emp 
|--
  EX (k0: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (retval = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k0)
).

Definition find_max_entail_wit_8 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (j: Z) (len: Z) (cur: Z) (i: Z) (PreH1 : (j < len)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (cur <> 0)) (PreH9 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (j: Z) (len: Z) (cur: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
  &&  emp
).

Definition find_max_entail_wit_8_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (j: Z) (len: Z) (cur: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ”
.

Definition find_max_entail_wit_8_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (j: Z) (len: Z) (cur: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ”
.

Definition find_max_entail_wit_8_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (j: Z) (len: Z) (cur: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
.

Definition find_max_entail_wit_9_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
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
  &&  “ (cur <> 0) ” 
  &&  “ (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l (unique + 1 ) ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ”
  &&  emp
).

Definition find_max_entail_wit_9_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ”
.

Definition find_max_entail_wit_9_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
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
  &&  “ (cur <> 0) ” 
  &&  “ (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l unique ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
  &&  emp
).

Definition find_max_entail_wit_9_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
.

Definition find_max_entail_wit_10 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (j: Z) (len: Z) (cur: Z) (i: Z) (PreH1 : (j >= len)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (cur <> 0)) (PreH9 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH10 : (0 <= j)) (PreH11 : (j <= len)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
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
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (j: Z) (len: Z) (cur: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j >= len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition find_max_entail_wit_10_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (best_idx: Z) (maxu: Z) (j: Z) (len: Z) (cur: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j >= len)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= len)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_11 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (i <> best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z))  (best_ptr: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i <> best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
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
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
).

Definition find_max_entail_wit_12 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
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
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_ptr: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
).

Definition find_max_entail_wit_12_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_ptr: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx best_ptr rows )
.

Definition find_max_entail_wit_13 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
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
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (k0 <= INT_MAX)) (PreH2 : (ch0 <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (j0 <= INT_MAX)) (PreH5 : (k0 >= INT_MIN)) (PreH6 : (ch0 >= INT_MIN)) (PreH7 : (len0 >= INT_MIN)) (PreH8 : (j0 >= INT_MIN)) (PreH9 : (retval < 0)) (PreH10 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH11 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 < words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < words_size_pre)) (PreH21 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH23 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
).

Definition find_max_entail_wit_13_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (k0 <= INT_MAX)) (PreH2 : (ch0 <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (j0 <= INT_MAX)) (PreH5 : (k0 >= INT_MIN)) (PreH6 : (ch0 >= INT_MIN)) (PreH7 : (len0 >= INT_MIN)) (PreH8 : (j0 >= INT_MIN)) (PreH9 : (retval < 0)) (PreH10 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH11 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 < words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < words_size_pre)) (PreH21 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH23 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval ) ”
.

Definition find_max_entail_wit_13_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (k0 <= INT_MAX)) (PreH2 : (ch0 <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (j0 <= INT_MAX)) (PreH5 : (k0 >= INT_MIN)) (PreH6 : (ch0 >= INT_MIN)) (PreH7 : (len0 >= INT_MIN)) (PreH8 : (j0 >= INT_MIN)) (PreH9 : (retval < 0)) (PreH10 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH11 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 < words_size_pre)) (PreH14 : (words_size_pre <= 100)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < words_size_pre)) (PreH21 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH23 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
.

Definition find_max_entail_wit_14_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= k0) ” 
  &&  “ (k0 <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (k0 <= 128) ” 
  &&  “ (0 <= k0) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_1_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
.

Definition find_max_entail_wit_14_1_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_1_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (k0 <= 128) ”
.

Definition find_max_entail_wit_14_1_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= k0) ”
.

Definition find_max_entail_wit_14_1_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) cmp )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z))  (ch0: Z)  (len0: Z)  (j0: Z)  (k: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (strcmp_negative_158 (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) cmp )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (ch0: Z)  (len0: Z)  (j0: Z)  (k: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= k0) ” 
  &&  “ (k0 <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (k0 <= 128) ” 
  &&  “ (0 <= k0) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_3_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_14_3_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_3_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (k0 <= 128) ”
.

Definition find_max_entail_wit_14_3_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= k0) ”
.

Definition find_max_entail_wit_14_3_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= k0) ” 
  &&  “ (k0 <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (k0 <= 128) ” 
  &&  “ (0 <= k0) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_4_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_14_4_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_4_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (k0 <= 128) ”
.

Definition find_max_entail_wit_14_4_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= k0) ”
.

Definition find_max_entail_wit_14_4_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= k0) ” 
  &&  “ (k0 <= 128) ” 
  &&  “ ((Zlength (seen_l)) = 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ ((Zlength (seen_l_2)) = 128) ” 
  &&  “ (k0 <= 128) ” 
  &&  “ (0 <= k0) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_5_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_14_5_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((Zlength (seen_l_2)) = 128) ”
.

Definition find_max_entail_wit_14_5_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (k0 <= 128) ”
.

Definition find_max_entail_wit_14_5_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k0: Z) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= k0) ”
.

Definition find_max_entail_wit_14_5_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (unique: Z) (cur: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_15 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (k: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : ((Zlength (seen_l_2)) = 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z))  (best_ptr: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
  &&  ((( &( "i" ) )) # Int  |-> words_size_pre)
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (k: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i <= words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : ((Zlength (seen_l_2)) = 128)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (best_ptr: Z) ,
  “ (i = words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
  &&  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
).

Definition find_max_entail_wit_16 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_ptr: Z) (seen_l_2: (@list Z)) (best_idx: Z) (maxu: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < words_size_pre)) (PreH7 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) ,
  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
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
  &&  (CharArray.full best_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_ptr: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (problem_158_spec_z rows best_idx ) ”
  &&  (CharArray.full best_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition find_max_entail_wit_16_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_ptr: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (problem_158_spec_z rows best_idx ) ”
.

Definition find_max_entail_wit_16_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_ptr: Z) (best_idx: Z) (maxu: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (best_prefix_state_158 rows words_size_pre best_idx maxu )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  (CharArray.full best_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
.

Definition find_max_return_wit_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx_2: Z) (max: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= best_idx_2)) (PreH6 : (best_idx_2 < words_size_pre)) (PreH7 : (problem_158_spec_z rows best_idx_2 )) ,
  (CharArray.full max (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))) (Znth (best_idx_2) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx_2 max rows )
  **  (((words_pre + (best_idx_2 * sizeof(PTR) ) )) # Ptr  |-> max)
|--
  EX (row_ptr: Z)  (best_idx: Z) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (max = row_ptr) ” 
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (cmp: Z) (unique: Z) (maxu: Z) (best_idx: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_idx = 0)) (PreH7 : (maxu = 0)) (PreH8 : (unique = 0)) (PreH9 : (cmp = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (best_prefix_state_158 rows 0 best_idx maxu )) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (k < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) k 0 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (reset_prefix_state_158 k seen_l )) ,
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
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) k 0 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (best_idx: Z) (maxu: Z) (k: Z) (i: Z)  __default__List_Z (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= k)) (PreH9 : (k <= 128)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (reset_prefix_state_158 k seen_l )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (k >= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_partial_solve_wit_5_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : ((Zlength ((zeros (128)))) = 128)) (PreH9 : (maxu <= 128)) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (PreH1 : (ch0 <= INT_MAX)) (PreH2 : (len0 <= INT_MAX)) (PreH3 : (j0 <= INT_MAX)) (PreH4 : (cmp0 <= INT_MAX)) (PreH5 : (unique0 <= INT_MAX)) (PreH6 : (best_idx <= INT_MAX)) (PreH7 : (maxu <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (words_size_pre <= INT_MAX)) (PreH10 : (ch0 >= INT_MIN)) (PreH11 : (len0 >= INT_MIN)) (PreH12 : (j0 >= INT_MIN)) (PreH13 : (cmp0 >= INT_MIN)) (PreH14 : (unique0 >= INT_MIN)) (PreH15 : (best_idx >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (words_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (rows_well_formed_158 rows words_size_pre )) (PreH23 : (problem_158_pre_z rows )) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (best_prefix_state_158 rows i best_idx maxu )) (PreH27 : ((Zlength ((zeros (128)))) = 128)) (PreH28 : (maxu <= 128)) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_5_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (PreH1 : (ch0 <= INT_MAX)) (PreH2 : (len0 <= INT_MAX)) (PreH3 : (j0 <= INT_MAX)) (PreH4 : (cmp0 <= INT_MAX)) (PreH5 : (unique0 <= INT_MAX)) (PreH6 : (best_idx <= INT_MAX)) (PreH7 : (maxu <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (words_size_pre <= INT_MAX)) (PreH10 : (ch0 >= INT_MIN)) (PreH11 : (len0 >= INT_MIN)) (PreH12 : (j0 >= INT_MIN)) (PreH13 : (cmp0 >= INT_MIN)) (PreH14 : (unique0 >= INT_MIN)) (PreH15 : (best_idx >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (words_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (rows_well_formed_158 rows words_size_pre )) (PreH23 : (problem_158_pre_z rows )) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (best_prefix_state_158 rows i best_idx maxu )) (PreH27 : ((Zlength ((zeros (128)))) = 128)) (PreH28 : (maxu <= 128)) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_5_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (PreH1 : (ch0 <= INT_MAX)) (PreH2 : (len0 <= INT_MAX)) (PreH3 : (j0 <= INT_MAX)) (PreH4 : (cmp0 <= INT_MAX)) (PreH5 : (unique0 <= INT_MAX)) (PreH6 : (best_idx <= INT_MAX)) (PreH7 : (maxu <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (words_size_pre <= INT_MAX)) (PreH10 : (ch0 >= INT_MIN)) (PreH11 : (len0 >= INT_MIN)) (PreH12 : (j0 >= INT_MIN)) (PreH13 : (cmp0 >= INT_MIN)) (PreH14 : (unique0 >= INT_MIN)) (PreH15 : (best_idx >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (words_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (rows_well_formed_158 rows words_size_pre )) (PreH23 : (problem_158_pre_z rows )) (PreH24 : (0 <= i)) (PreH25 : (i < words_size_pre)) (PreH26 : (best_prefix_state_158 rows i best_idx maxu )) (PreH27 : ((Zlength ((zeros (128)))) = 128)) (PreH28 : (maxu <= 128)) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_5_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) (PreH8 : ((Zlength ((zeros (128)))) = 128)) (PreH9 : (maxu <= 128)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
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
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ ((Zlength ((zeros (128)))) = 128) ” 
  &&  “ (maxu <= 128) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
.

Definition find_max_partial_solve_wit_5 := find_max_partial_solve_wit_5_pure -> find_max_partial_solve_wit_5_aux.

Definition find_max_partial_solve_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (cur <> 0)) (PreH8 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH9 : (0 <= j)) (PreH10 : (j < len)) (PreH11 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH12 : (0 <= ch)) (PreH13 : (ch < 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |-> (Znth ch seen_l 0))
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition find_max_partial_solve_wit_7 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (maxu: Z) (best_idx: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (cur <> 0)) (PreH10 : (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j < len)) (PreH13 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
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
  &&  “ (cur <> 0) ” 
  &&  “ (len = ((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition find_max_partial_solve_wit_8_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k0 <= INT_MAX)) (PreH2 : (ch0 <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (j0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (maxu <= INT_MAX)) (PreH7 : (unique <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (k0 >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (len0 >= INT_MIN)) (PreH14 : (j0 >= INT_MIN)) (PreH15 : (cmp0 >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (unique >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH23 : (0 < words_size_pre)) (PreH24 : (words_size_pre <= 100)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (0 <= i)) (PreH28 : (i < words_size_pre)) (PreH29 : (0 <= best_idx)) (PreH30 : (best_idx < words_size_pre)) (PreH31 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH32 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_8_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k0 <= INT_MAX)) (PreH2 : (ch0 <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (j0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (maxu <= INT_MAX)) (PreH7 : (unique <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (k0 >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (len0 >= INT_MIN)) (PreH14 : (j0 >= INT_MIN)) (PreH15 : (cmp0 >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (unique >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH23 : (0 < words_size_pre)) (PreH24 : (words_size_pre <= 100)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (0 <= i)) (PreH28 : (i < words_size_pre)) (PreH29 : (0 <= best_idx)) (PreH30 : (best_idx < words_size_pre)) (PreH31 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH32 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_8_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k0 <= INT_MAX)) (PreH2 : (ch0 <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (j0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (maxu <= INT_MAX)) (PreH7 : (unique <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (k0 >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (len0 >= INT_MIN)) (PreH14 : (j0 >= INT_MIN)) (PreH15 : (cmp0 >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (unique >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH23 : (0 < words_size_pre)) (PreH24 : (words_size_pre <= 100)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (0 <= i)) (PreH28 : (i < words_size_pre)) (PreH29 : (0 <= best_idx)) (PreH30 : (best_idx < words_size_pre)) (PreH31 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH32 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_8_pure_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k0 <= INT_MAX)) (PreH2 : (ch0 <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (j0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (maxu <= INT_MAX)) (PreH7 : (unique <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (k0 >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (len0 >= INT_MIN)) (PreH14 : (j0 >= INT_MIN)) (PreH15 : (cmp0 >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (unique >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH23 : (0 < words_size_pre)) (PreH24 : (words_size_pre <= 100)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (0 <= i)) (PreH28 : (i < words_size_pre)) (PreH29 : (0 <= best_idx)) (PreH30 : (best_idx < words_size_pre)) (PreH31 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH32 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_8_pure_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cmp0: Z) (j0: Z) (len0: Z) (ch0: Z) (k0: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k0 <= INT_MAX)) (PreH2 : (ch0 <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (j0 <= INT_MAX)) (PreH5 : (cmp0 <= INT_MAX)) (PreH6 : (maxu <= INT_MAX)) (PreH7 : (unique <= INT_MAX)) (PreH8 : (best_idx <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (words_size_pre <= INT_MAX)) (PreH11 : (k0 >= INT_MIN)) (PreH12 : (ch0 >= INT_MIN)) (PreH13 : (len0 >= INT_MIN)) (PreH14 : (j0 >= INT_MIN)) (PreH15 : (cmp0 >= INT_MIN)) (PreH16 : (maxu >= INT_MIN)) (PreH17 : (unique >= INT_MIN)) (PreH18 : (best_idx >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (words_size_pre >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH23 : (0 < words_size_pre)) (PreH24 : (words_size_pre <= 100)) (PreH25 : (rows_well_formed_158 rows words_size_pre )) (PreH26 : (problem_158_pre_z rows )) (PreH27 : (0 <= i)) (PreH28 : (i < words_size_pre)) (PreH29 : (0 <= best_idx)) (PreH30 : (best_idx < words_size_pre)) (PreH31 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH32 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH33 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_8_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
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
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (maxu = (row_unique_count_z_158 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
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
Axiom proof_of_find_max_entail_wit_9_1 : find_max_entail_wit_9_1.
Axiom proof_of_find_max_entail_wit_9_2 : find_max_entail_wit_9_2.
Axiom proof_of_find_max_entail_wit_10 : find_max_entail_wit_10.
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
Axiom proof_of_find_max_partial_solve_wit_4 : find_max_partial_solve_wit_4.
Axiom proof_of_find_max_partial_solve_wit_5_pure : find_max_partial_solve_wit_5_pure.
Axiom proof_of_find_max_partial_solve_wit_5 : find_max_partial_solve_wit_5.
Axiom proof_of_find_max_partial_solve_wit_6 : find_max_partial_solve_wit_6.
Axiom proof_of_find_max_partial_solve_wit_7 : find_max_partial_solve_wit_7.
Axiom proof_of_find_max_partial_solve_wit_8_pure : find_max_partial_solve_wit_8_pure.
Axiom proof_of_find_max_partial_solve_wit_8 : find_max_partial_solve_wit_8.

End VC_Correct.
