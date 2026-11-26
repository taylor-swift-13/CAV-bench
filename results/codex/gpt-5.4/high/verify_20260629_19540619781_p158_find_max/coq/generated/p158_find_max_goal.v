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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max0: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (k <= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (maxu = 0)) (PreH6 : (unique = 0)) (PreH7 : (cmp = 0)) (PreH8 : (best_idx = 0)) (PreH9 : (cur = 0)) (PreH10 : (i = 0)) (PreH11 : (j = 0)) (PreH12 : (len = 0)) (PreH13 : (ch = 0)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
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
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max0: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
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
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_14 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max0: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max0: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (max0: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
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
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (ch0: Z) (len0: Z) (k0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_18 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (PreH1 : (0 <= k)) (PreH2 : (k <= 128)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_19 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_20 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_21 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (ch0: Z) (len0: Z) (j0: Z) (cmp0: Z) (unique0: Z) (cur0: Z) (max0: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_22 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (k0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_23 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max0: Z) (cmp0: Z) (j0: Z) (k0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_24 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max0: Z) (cmp0: Z) (k0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_25 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < words_size_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < len)) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH8 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH9 : (0 <= ch)) (PreH10 : (ch < 128)) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_26 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_27 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
).

Definition find_max_safety_wit_27_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((unique + 1 ) <= INT_MAX) ”
.

Definition find_max_safety_wit_27_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (unique + 1 )) ”
.

Definition find_max_safety_wit_28 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_29 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_30 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_31 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_32 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max0: Z) (cmp0: Z) (row_ptr: Z) (k0: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_33 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < words_size_pre)) (PreH8 : (i <> best_idx)) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_34 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (ch0: Z) (k0: Z) (row_ptr: Z) (cmp0: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_35 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (ch0: Z) (k0: Z) (row_ptr: Z) (cmp0: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_36 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_37 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_38 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_39 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_40 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (ch0: Z) (k0: Z) (row_ptr: Z) (cmp0: Z) (max0: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= len)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_41 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (ch0: Z) (k0: Z) (row_ptr: Z) (cmp0: Z) (max0: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= len)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_42 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (ch0: Z) (k0: Z) (row_ptr: Z) (cmp0: Z) (max0: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= len)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_43 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (ch0: Z) (k0: Z) (row_ptr: Z) (cmp0: Z) (max0: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= len)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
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
  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 0 (zeros (0)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  TT && emp 
|--
  “ ((zeros (0)) = (@nil Z)) ”
  &&  emp
).

Definition find_max_entail_wit_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) ,
  TT && emp 
|--
  “ ((zeros (0)) = (@nil Z)) ”
.

Definition find_max_entail_wit_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (zeros ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  TT && emp 
|--
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ”
  &&  emp
).

Definition find_max_entail_wit_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  TT && emp 
|--
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ”
.

Definition find_max_entail_wit_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
).

Definition find_max_entail_wit_3_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  “ (best_prefix_state_158 rows 0 best_idx maxu ) ”
.

Definition find_max_entail_wit_3_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
.

Definition find_max_entail_wit_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 0 (zeros (0)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ ((zeros (0)) = (@nil Z)) ”
  &&  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
).

Definition find_max_entail_wit_4_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ ((zeros (0)) = (@nil Z)) ”
.

Definition find_max_entail_wit_4_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  (IntArray.undef_seg ( &( "seen" ) ) 0 128 )
.

Definition find_max_entail_wit_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (zeros ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ”
  &&  emp
).

Definition find_max_entail_wit_5_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ”
.

Definition find_max_entail_wit_6 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
).

Definition find_max_entail_wit_6_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
.

Definition find_max_entail_wit_7 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition find_max_entail_wit_7_split_goal_spatial := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition find_max_entail_wit_8 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l 0 ) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition find_max_entail_wit_8_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ”
.

Definition find_max_entail_wit_8_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (maxu: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition find_max_entail_wit_9 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (j < len)) (PreH2 : (0 <= i)) (PreH3 : (i < words_size_pre)) (PreH4 : (0 <= j)) (PreH5 : (j <= len)) (PreH6 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
  &&  emp
).

Definition find_max_entail_wit_9_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ”
.

Definition find_max_entail_wit_9_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ”
.

Definition find_max_entail_wit_9_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (j < len)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ”
.

Definition find_max_entail_wit_10_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l_2)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l (unique + 1 ) ) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ”
  &&  emp
).

Definition find_max_entail_wit_10_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ”
.

Definition find_max_entail_wit_10_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (row_ptr: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l unique ) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
  &&  emp
).

Definition find_max_entail_wit_10_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
.

Definition find_max_entail_wit_11 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (ch0: Z) (row_ptr: Z) (cmp0: Z) (PreH1 : (i <> best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= len)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (best_ptr: Z)  (seen_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique ) ”
  &&  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l_2: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (ch0: Z) (row_ptr: Z) (cmp0: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (ch0 <= INT_MAX)) (PreH4 : (cmp0 <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (ch0 >= INT_MIN)) (PreH8 : (cmp0 >= INT_MIN)) (PreH9 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH10 : (i <> best_idx)) (PreH11 : (unique = maxu)) (PreH12 : (unique <= maxu)) (PreH13 : (j >= len)) (PreH14 : (0 <= i)) (PreH15 : (i < words_size_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= len)) (PreH18 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH19 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) (PreH20 : (0 < words_size_pre)) (PreH21 : (words_size_pre <= 100)) (PreH22 : (rows_well_formed_158 rows words_size_pre )) (PreH23 : (problem_158_pre_z rows )) (PreH24 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
|--
  EX (best_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l_2 unique ) ”
  &&  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
).

Definition find_max_entail_wit_12 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < words_size_pre)) (PreH5 : (i <> best_idx)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l_2 unique )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
|--
  EX (seen_l: (@list Z))  (cmp0: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < words_size_pre)) (PreH7 : (i <> best_idx)) (PreH8 : (0 < words_size_pre)) (PreH9 : (words_size_pre <= 100)) (PreH10 : (rows_well_formed_158 rows words_size_pre )) (PreH11 : (problem_158_pre_z rows )) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l_2 unique )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
|--
  EX (cmp0: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l_2 unique ) ”
  &&  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
).

Definition find_max_entail_wit_13_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (unique > maxu)) (PreH2 : (j >= len)) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (0 < words_size_pre)) (PreH10 : (words_size_pre <= 100)) (PreH11 : (rows_well_formed_158 rows words_size_pre )) (PreH12 : (problem_158_pre_z rows )) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= len)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ (seen_l = (zeros (128))) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_1_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= len)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ”
.

Definition find_max_entail_wit_13_1_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= len)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (seen_l = (zeros (128))) ”
.

Definition find_max_entail_wit_13_1_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique > maxu)) (PreH3 : (j >= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= len)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_13_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  EX (ch0: Z)  (len0: Z)  (j0: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  EX (ch0: Z)  (len0: Z)  (j0: Z) ,
  “ (seen_l = (zeros (128))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  EX (ch0: Z)  (len0: Z)  (j0: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
|--
  EX (ch0: Z)  (len0: Z)  (j0: Z) ,
  “ (seen_l = (zeros (128))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (j >= len)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= len)) (PreH8 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= len)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (seen_l = (zeros (128))) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_4_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= len)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_13_4_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= len)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (seen_l = (zeros (128))) ”
.

Definition find_max_entail_wit_13_4_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (unique <> maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= len)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_13_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (j >= len)) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= len)) (PreH9 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH11 : (0 < words_size_pre)) (PreH12 : (words_size_pre <= 100)) (PreH13 : (rows_well_formed_158 rows words_size_pre )) (PreH14 : (problem_158_pre_z rows )) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= len)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (seen_l = (zeros (128))) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_13_5_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= len)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ”
.

Definition find_max_entail_wit_13_5_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= len)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (seen_l = (zeros (128))) ”
.

Definition find_max_entail_wit_13_5_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (seen_l: (@list Z)) (unique: Z) (len: Z) (j: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (i = best_idx)) (PreH3 : (unique = maxu)) (PreH4 : (unique <= maxu)) (PreH5 : (j >= len)) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= len)) (PreH10 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_14 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
  &&  ((( &( "i" ) )) # Int  |-> words_size_pre)
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= words_size_pre)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (i = words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows words_size_pre best_idx maxu ) ”
  &&  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition find_max_return_wit_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (maxu: Z) (best_idx_2: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (best_prefix_state_158 rows words_size_pre best_idx_2 maxu )) ,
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (maxu: Z) (best_idx_2: Z) (PreH1 : (0 <= (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (best_prefix_state_158 rows words_size_pre best_idx_2 maxu )) ,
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (ch: Z) (len: Z) (j: Z) (i: Z) (cur: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (maxu = 0)) (PreH7 : (unique = 0)) (PreH8 : (cmp = 0)) (PreH9 : (best_idx = 0)) (PreH10 : (cur = 0)) (PreH11 : (i = 0)) (PreH12 : (j = 0)) (PreH13 : (len = 0)) (PreH14 : (ch = 0)) (PreH15 : (rows_well_formed_158 rows words_size_pre )) (PreH16 : (problem_158_pre_z rows )) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (k < 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (maxu = 0) ” 
  &&  “ (unique = 0) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (maxu: Z) (i: Z) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 <= i)) (PreH5 : (i < words_size_pre)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) ,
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
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_4_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (k0: Z) (len0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) ,
  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (k0: Z) (len0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (words_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (ch0 <= INT_MAX)) (PreH6 : (len0 <= INT_MAX)) (PreH7 : (k0 <= INT_MAX)) (PreH8 : (j0 <= INT_MAX)) (PreH9 : (cmp0 <= INT_MAX)) (PreH10 : (unique0 <= INT_MAX)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (maxu >= INT_MIN)) (PreH13 : (words_size_pre >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (ch0 >= INT_MIN)) (PreH16 : (len0 >= INT_MIN)) (PreH17 : (k0 >= INT_MIN)) (PreH18 : (j0 >= INT_MIN)) (PreH19 : (cmp0 >= INT_MIN)) (PreH20 : (unique0 >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= i)) (PreH23 : (i < words_size_pre)) (PreH24 : (0 < words_size_pre)) (PreH25 : (words_size_pre <= 100)) (PreH26 : (rows_well_formed_158 rows words_size_pre )) (PreH27 : (problem_158_pre_z rows )) (PreH28 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_4_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (k0: Z) (len0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (words_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (ch0 <= INT_MAX)) (PreH6 : (len0 <= INT_MAX)) (PreH7 : (k0 <= INT_MAX)) (PreH8 : (j0 <= INT_MAX)) (PreH9 : (cmp0 <= INT_MAX)) (PreH10 : (unique0 <= INT_MAX)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (maxu >= INT_MIN)) (PreH13 : (words_size_pre >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (ch0 >= INT_MIN)) (PreH16 : (len0 >= INT_MIN)) (PreH17 : (k0 >= INT_MIN)) (PreH18 : (j0 >= INT_MIN)) (PreH19 : (cmp0 >= INT_MIN)) (PreH20 : (unique0 >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= i)) (PreH23 : (i < words_size_pre)) (PreH24 : (0 < words_size_pre)) (PreH25 : (words_size_pre <= 100)) (PreH26 : (rows_well_formed_158 rows words_size_pre )) (PreH27 : (problem_158_pre_z rows )) (PreH28 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_4_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (max0: Z) (unique0: Z) (cmp0: Z) (j0: Z) (k0: Z) (len0: Z) (ch0: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (words_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (ch0 <= INT_MAX)) (PreH6 : (len0 <= INT_MAX)) (PreH7 : (k0 <= INT_MAX)) (PreH8 : (j0 <= INT_MAX)) (PreH9 : (cmp0 <= INT_MAX)) (PreH10 : (unique0 <= INT_MAX)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (maxu >= INT_MIN)) (PreH13 : (words_size_pre >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (ch0 >= INT_MIN)) (PreH16 : (len0 >= INT_MIN)) (PreH17 : (k0 >= INT_MIN)) (PreH18 : (j0 >= INT_MIN)) (PreH19 : (cmp0 >= INT_MIN)) (PreH20 : (unique0 >= INT_MIN)) (PreH21 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH22 : (0 <= i)) (PreH23 : (i < words_size_pre)) (PreH24 : (0 < words_size_pre)) (PreH25 : (words_size_pre <= 100)) (PreH26 : (rows_well_formed_158 rows words_size_pre )) (PreH27 : (problem_158_pre_z rows )) (PreH28 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "unique" ) )) # Int  |-> unique0)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_4_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
.

Definition find_max_partial_solve_wit_4 := find_max_partial_solve_wit_4_pure -> find_max_partial_solve_wit_4_aux.

Definition find_max_partial_solve_wit_5 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 <= j)) (PreH4 : (j < len)) (PreH5 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH7 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH8 : (0 <= ch)) (PreH9 : (ch < 128)) (PreH10 : (0 < words_size_pre)) (PreH11 : (words_size_pre <= 100)) (PreH12 : (rows_well_formed_158 rows words_size_pre )) (PreH13 : (problem_158_pre_z rows )) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |-> (Znth ch seen_l 0))
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (row_ptr: Z) (i: Z) (j: Z) (len: Z) (unique: Z) (ch: Z) (maxu: Z) (best_idx: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < words_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j < len)) (PreH7 : (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) (PreH9 : (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0)))) (PreH10 : (0 <= ch)) (PreH11 : (ch < 128)) (PreH12 : (0 < words_size_pre)) (PreH13 : (words_size_pre <= 100)) (PreH14 : (rows_well_formed_158 rows words_size_pre )) (PreH15 : (problem_158_pre_z rows )) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth ch seen_l 0) = 0) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (len = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ” 
  &&  “ (ch = (Znth (j) ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))) (0))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition find_max_partial_solve_wit_7_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (cmp0: Z) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < words_size_pre)) (PreH5 : (i <> best_idx)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (cmp0: Z) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (unique <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (words_size_pre <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (k0 <= INT_MAX)) (PreH7 : (cmp0 <= INT_MAX)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (words_size_pre >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (k0 >= INT_MIN)) (PreH14 : (cmp0 >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < words_size_pre)) (PreH21 : (i <> best_idx)) (PreH22 : (0 < words_size_pre)) (PreH23 : (words_size_pre <= 100)) (PreH24 : (rows_well_formed_158 rows words_size_pre )) (PreH25 : (problem_158_pre_z rows )) (PreH26 : (best_prefix_state_158 rows i best_idx maxu )) (PreH27 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_7_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (cmp0: Z) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (unique <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (words_size_pre <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (k0 <= INT_MAX)) (PreH7 : (cmp0 <= INT_MAX)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (words_size_pre >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (k0 >= INT_MIN)) (PreH14 : (cmp0 >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < words_size_pre)) (PreH21 : (i <> best_idx)) (PreH22 : (0 < words_size_pre)) (PreH23 : (words_size_pre <= 100)) (PreH24 : (rows_well_formed_158 rows words_size_pre )) (PreH25 : (problem_158_pre_z rows )) (PreH26 : (best_prefix_state_158 rows i best_idx maxu )) (PreH27 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (cmp0: Z) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (unique <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (words_size_pre <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (k0 <= INT_MAX)) (PreH7 : (cmp0 <= INT_MAX)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (words_size_pre >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (k0 >= INT_MIN)) (PreH14 : (cmp0 >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < words_size_pre)) (PreH21 : (i <> best_idx)) (PreH22 : (0 < words_size_pre)) (PreH23 : (words_size_pre <= 100)) (PreH24 : (rows_well_formed_158 rows words_size_pre )) (PreH25 : (problem_158_pre_z rows )) (PreH26 : (best_prefix_state_158 rows i best_idx maxu )) (PreH27 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (cmp0: Z) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (unique <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (words_size_pre <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (k0 <= INT_MAX)) (PreH7 : (cmp0 <= INT_MAX)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (words_size_pre >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (k0 >= INT_MIN)) (PreH14 : (cmp0 >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < words_size_pre)) (PreH21 : (i <> best_idx)) (PreH22 : (0 < words_size_pre)) (PreH23 : (words_size_pre <= 100)) (PreH24 : (rows_well_formed_158 rows words_size_pre )) (PreH25 : (problem_158_pre_z rows )) (PreH26 : (best_prefix_state_158 rows i best_idx maxu )) (PreH27 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_7_pure_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (cmp0: Z) (k0: Z) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (unique <= INT_MAX)) (PreH2 : (maxu <= INT_MAX)) (PreH3 : (words_size_pre <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (k0 <= INT_MAX)) (PreH7 : (cmp0 <= INT_MAX)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (maxu >= INT_MIN)) (PreH10 : (words_size_pre >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (k0 >= INT_MIN)) (PreH14 : (cmp0 >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH17 : (0 <= i)) (PreH18 : (i < words_size_pre)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < words_size_pre)) (PreH21 : (i <> best_idx)) (PreH22 : (0 < words_size_pre)) (PreH23 : (words_size_pre <= 100)) (PreH24 : (rows_well_formed_158 rows words_size_pre )) (PreH25 : (problem_158_pre_z rows )) (PreH26 : (best_prefix_state_158 rows i best_idx maxu )) (PreH27 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (CharArray.full best_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> best_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp0)
  **  ((( &( "k" ) )) # Int  |-> k0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_7_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_ptr: Z) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (PreH1 : (0 <= i)) (PreH2 : (i < words_size_pre)) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < words_size_pre)) (PreH5 : (i <> best_idx)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique )) ,
  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) seen_l unique ) ”
  &&  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string best_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i row_ptr best_idx best_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> best_ptr)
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
