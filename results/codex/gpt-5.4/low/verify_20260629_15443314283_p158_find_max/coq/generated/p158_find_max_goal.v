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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (0 <= words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= k)) (PreH6 : (k <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_13 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_14 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_15 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_16 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (ch: Z) (len: Z) (j: Z) (i: Z) (best_idx: Z) (cmp: Z) (unique: Z) (maxu: Z) (cur: Z) (max: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_17 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (ch: Z) (len: Z) (j: Z) (k: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 128 seen_l )) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_18 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (ch: Z) (len: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique)) (PreH12 : (unique <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (0 <= k)) (PreH15 : (k <= 128)) (PreH16 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (128 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 128) ”
.

Definition find_max_safety_wit_19 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (ch: Z) (len: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_20 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (ch: Z) (len: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition find_max_safety_wit_21 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (ch: Z) (len: Z) (j: Z) (cmp: Z) (cur: Z) (max: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (k) (0) (seen_l)) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_22 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max: Z) (cur: Z) (cmp: Z) (best_idx: Z) (j: Z) (k: Z) (ch: Z) (i: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (cur <> 0)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_23 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max: Z) (cur: Z) (cmp: Z) (best_idx: Z) (j: Z) (k: Z) (ch: Z) (i: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (cur <> 0)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_24 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max: Z) (cur: Z) (cmp: Z) (best_idx: Z) (k: Z) (ch: Z) (i: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (cur <> 0)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_25 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j < len)) (PreH15 : (0 <= ch)) (PreH16 : (ch < 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (0 <= maxu)) (PreH20 : (maxu <= 128)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_26 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_27 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((unique + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (unique + 1 )) ”
.

Definition find_max_safety_wit_28 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_29 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_30 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 (replace_Znth (ch) (1) (seen_l)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> (unique + 1 ))
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_31 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition find_max_safety_wit_32 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_33 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (i <> best_idx)) (PreH13 : (unique = maxu)) (PreH14 : (cur <> 0)) (PreH15 : (max <> 0)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_max_safety_wit_34 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (0 <= maxu)) (PreH17 : (maxu <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_35 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (0 <= maxu)) (PreH17 : (maxu <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> unique)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_36 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (cur <> 0)) (PreH16 : (max <> 0)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_37 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (cur <> 0)) (PreH16 : (max <> 0)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_38 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (cur <> 0)) (PreH16 : (max <> 0)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_39 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (cur <> 0)) (PreH16 : (max <> 0)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_40 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= maxu)) (PreH18 : (maxu <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_41 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= maxu)) (PreH18 : (maxu <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_max_safety_wit_42 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (cur <> 0)) (PreH14 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition find_max_safety_wit_43 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (cur <> 0)) (PreH14 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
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
  “ (0 <= words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ”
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (app ((zeros (k))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (0 <= words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ”
  &&  (IntArray.seg ( &( "seen" ) ) 0 (k + 1 ) (zeros ((k + 1 ))) )
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  TT && emp 
|--
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ”
  &&  emp
).

Definition find_max_entail_wit_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  TT && emp 
|--
  “ ((app ((zeros (k))) ((cons (0) ((@nil Z))))) = (zeros ((k + 1 )))) ”
.

Definition find_max_entail_wit_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (best_idx: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (best_idx: Z) (unique: Z) (maxu: Z) (PreH1 : (k >= 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
|--
  EX (seen_l: (@list Z)) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows 0 best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
).

Definition find_max_entail_wit_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (k: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 128 seen_l_2 )) ,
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (reset_prefix_state_158 0 seen_l ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (k: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 128 seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen_l_2 ) ”
  &&  emp
).

Definition find_max_entail_wit_4_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (k: Z) (PreH1 : (i < words_size_pre)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 128 seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 0 seen_l_2 ) ”
.

Definition find_max_entail_wit_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (reset_prefix_state_158 k seen_l_2 )) ,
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= 128) ” 
  &&  “ (reset_prefix_state_158 (k + 1 ) seen_l ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
  &&  emp
).

Definition find_max_entail_wit_5_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (reset_prefix_state_158 k seen_l_2 )) ,
  TT && emp 
|--
  “ (reset_prefix_state_158 (k + 1 ) (replace_Znth (k) (0) (seen_l_2)) ) ”
.

Definition find_max_entail_wit_6 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
|--
  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (row_ptr <> 0) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (row_ptr <> 0) ” 
  &&  “ (row_ptr = row_ptr_2) ” 
  &&  “ (seen_l = (zeros (128))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
).

Definition find_max_entail_wit_6_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_entail_wit_6_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_entail_wit_6_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
|--
  “ (row_ptr <> 0) ”
.

Definition find_max_entail_wit_6_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition find_max_entail_wit_6_split_goal_5 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
|--
  “ (seen_l = (zeros (128))) ”
.

Definition find_max_entail_wit_6_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (k >= 128)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (0 <= k)) (PreH17 : (k <= 128)) (PreH18 : (reset_prefix_state_158 k seen_l )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr_2 rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
.

Definition find_max_entail_wit_7 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (best_idx: Z) (k: Z) (i: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (0 <= maxu)) (PreH12 : (maxu <= 128)) (PreH13 : (0 <= unique)) (PreH14 : (unique <= 128)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (cur <> 0)) (PreH17 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (retval = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 128) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 seen_l 0 ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (cur: Z) (best_idx: Z) (k: Z) (i: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (cur <> 0)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  emp
).

Definition find_max_entail_wit_7_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (cur: Z) (best_idx: Z) (k: Z) (i: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (cur <> 0)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) 0 (zeros (128)) 0 ) ”
.

Definition find_max_entail_wit_7_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (cur: Z) (best_idx: Z) (k: Z) (i: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (cur <> 0)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= retval) ”
.

Definition find_max_entail_wit_7_split_goal_3 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (cur: Z) (best_idx: Z) (k: Z) (i: Z) (maxu: Z) (unique: Z) (retval: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx maxu )) (PreH18 : (cur <> 0)) (PreH19 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (retval = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition find_max_entail_wit_8 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (j: Z) (len: Z) (cur: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (j < len)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (0 <= ch)) (PreH16 : (ch < 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (0 <= maxu)) (PreH20 : (maxu <= 128)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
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
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition find_max_entail_wit_9 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (cur <> 0)) (PreH11 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j < len)) (PreH15 : (0 <= ch)) (PreH16 : (ch < 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (0 <= maxu)) (PreH20 : (maxu <= 128)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ”
  &&  emp
).

Definition find_max_entail_wit_9_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j < len)) (PreH15 : (0 <= ch)) (PreH16 : (ch < 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (0 <= maxu)) (PreH20 : (maxu <= 128)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0) < 128) ”
.

Definition find_max_entail_wit_9_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j < len)) (PreH15 : (0 <= ch)) (PreH16 : (ch < 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (0 <= maxu)) (PreH20 : (maxu <= 128)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) 0)) ”
.

Definition find_max_entail_wit_10_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 <= (unique + 1 )) ” 
  &&  “ ((unique + 1 ) <= 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l (unique + 1 ) ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ” 
  &&  “ ((unique + 1 ) <= 128) ”
  &&  emp
).

Definition find_max_entail_wit_10_1_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) (replace_Znth (ch) (1) (seen_l_2)) (unique + 1 ) ) ”
.

Definition find_max_entail_wit_10_1_split_goal_2 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ ((unique + 1 ) <= 128) ”
.

Definition find_max_entail_wit_10_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l unique ) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
  &&  emp
).

Definition find_max_entail_wit_10_2_split_goal_1 := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l_2 0) <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  TT && emp 
|--
  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) (j + 1 ) seen_l_2 unique ) ”
.

Definition find_max_entail_wit_11 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (j: Z) (len: Z) (cur: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (j >= len)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (0 <= ch)) (PreH16 : (ch < 128)) (PreH17 : (0 <= unique)) (PreH18 : (unique <= 128)) (PreH19 : (0 <= maxu)) (PreH20 : (maxu <= 128)) (PreH21 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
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
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (j: Z) (len: Z) (cur: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (ch >= INT_MIN)) (PreH4 : (j >= INT_MIN)) (PreH5 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (j >= len)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (0 <= i)) (PreH12 : (i < words_size_pre)) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < words_size_pre)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (cur <> 0)) (PreH17 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (0 <= j)) (PreH19 : (j <= len)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (0 <= unique)) (PreH23 : (unique <= 128)) (PreH24 : (0 <= maxu)) (PreH25 : (maxu <= 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_11_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (j: Z) (len: Z) (cur: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (ch >= INT_MIN)) (PreH4 : (j >= INT_MIN)) (PreH5 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (j >= len)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (0 <= i)) (PreH12 : (i < words_size_pre)) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < words_size_pre)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (cur <> 0)) (PreH17 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (0 <= j)) (PreH19 : (j <= len)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (0 <= unique)) (PreH23 : (unique <= 128)) (PreH24 : (0 <= maxu)) (PreH25 : (maxu <= 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition find_max_entail_wit_11_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (unique: Z) (ch: Z) (j: Z) (len: Z) (cur: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (ch >= INT_MIN)) (PreH4 : (j >= INT_MIN)) (PreH5 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (j >= len)) (PreH7 : (0 < words_size_pre)) (PreH8 : (words_size_pre <= 100)) (PreH9 : (rows_well_formed_158 rows words_size_pre )) (PreH10 : (problem_158_pre_z rows )) (PreH11 : (0 <= i)) (PreH12 : (i < words_size_pre)) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < words_size_pre)) (PreH15 : (best_prefix_state_158 rows i best_idx maxu )) (PreH16 : (cur <> 0)) (PreH17 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (0 <= j)) (PreH19 : (j <= len)) (PreH20 : (0 <= ch)) (PreH21 : (ch < 128)) (PreH22 : (0 <= unique)) (PreH23 : (unique <= 128)) (PreH24 : (0 <= maxu)) (PreH25 : (maxu <= 128)) (PreH26 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l_2 unique )) ,
  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_entail_wit_12 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (i <> best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (cur <> 0)) (PreH14 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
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
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (cur <> 0) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (i <> best_idx)) (PreH4 : (unique = maxu)) (PreH5 : (unique <= maxu)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (cur <> 0)) (PreH16 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) ,
  ((( &( "len" ) )) # Int  |-> len)
|--
  TT && emp 
).

Definition find_max_entail_wit_12_split_goal_emp := 
forall (words_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (i <> best_idx)) (PreH4 : (unique = maxu)) (PreH5 : (unique <= maxu)) (PreH6 : (0 < words_size_pre)) (PreH7 : (words_size_pre <= 100)) (PreH8 : (rows_well_formed_158 rows words_size_pre )) (PreH9 : (problem_158_pre_z rows )) (PreH10 : (0 <= i)) (PreH11 : (i < words_size_pre)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < words_size_pre)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (cur <> 0)) (PreH16 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH17 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) ,
  ((( &( "len" ) )) # Int  |-> len)
|--
  TT && emp 
.

Definition find_max_entail_wit_13 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (cur: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (i <> best_idx)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = maxu)) (PreH13 : (cur <> 0)) ,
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_ptr <> 0) ”
  &&  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx row_ptr rows )
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string row_ptr (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (cur: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (i <> best_idx)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = maxu)) (PreH13 : (cur <> 0)) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (row_ptr <> 0) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx row_ptr rows )
).

Definition find_max_entail_wit_13_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (cur: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (i <> best_idx)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = maxu)) (PreH13 : (cur <> 0)) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (row_ptr <> 0) ”
.

Definition find_max_entail_wit_13_split_goal_spatial := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (cur: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (i <> best_idx)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (unique = maxu)) (PreH13 : (cur <> 0)) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx row_ptr rows )
.

Definition find_max_entail_wit_14_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (0 <= maxu)) (PreH17 : (maxu <= 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (unique > maxu)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (cur <> 0)) (PreH12 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (0 <= maxu)) (PreH17 : (maxu <= 128)) ,
  TT && emp 
|--
  EX (ch: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i unique ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
).

Definition find_max_entail_wit_14_2 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (cur <> 0)) (PreH16 : (max <> 0)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (len: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (retval < 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (cur <> 0)) (PreH16 : (max <> 0)) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  EX (ch: Z)  (len: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) i maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_3 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (cur <> 0)) (PreH16 : (max <> 0)) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (len: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (retval: Z) (PreH1 : (retval >= 0)) (PreH2 : (strcmp_result (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) retval )) (PreH3 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i < words_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < words_size_pre)) (PreH13 : (i <> best_idx)) (PreH14 : (unique = maxu)) (PreH15 : (cur <> 0)) (PreH16 : (max <> 0)) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  EX (ch: Z)  (len: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharPtrArray2.full words_pre words_size_pre rows )
).

Definition find_max_entail_wit_14_4 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= maxu)) (PreH18 : (maxu <= 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (unique <> maxu)) (PreH2 : (unique <= maxu)) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (0 <= maxu)) (PreH18 : (maxu <= 128)) ,
  TT && emp 
|--
  EX (ch: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
).

Definition find_max_entail_wit_14_5 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (cur <> 0)) (PreH14 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l_2 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (seen_l: (@list Z))  (ch: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
) \/
(
forall (words_size_pre: Z) (rows: (@list (@list Z))) (seen_l_2: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (unique: Z) (PreH1 : (i = best_idx)) (PreH2 : (unique = maxu)) (PreH3 : (unique <= maxu)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (best_prefix_state_158 rows i best_idx maxu )) (PreH13 : (cur <> 0)) (PreH14 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (unique = (row_unique_count_z_158 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) ,
  TT && emp 
|--
  EX (ch: Z)  (j: Z)  (k: Z) ,
  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows (i + 1 ) best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l_2 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Int  |-> ch)
).

Definition find_max_return_wit_1 := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (maxu: Z) (best_idx_2: Z) (i: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx_2 rows __default__List_Z))))) (PreH2 : (i >= words_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i <= words_size_pre)) (PreH11 : (0 <= best_idx_2)) (PreH12 : (best_idx_2 < words_size_pre)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx_2 maxu )) (PreH18 : (reset_prefix_state_158 128 seen_l )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (maxu: Z) (best_idx_2: Z) (i: Z) (k: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx_2 rows __default__List_Z))))) (PreH2 : (i >= words_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k <= 128)) (PreH5 : (0 < words_size_pre)) (PreH6 : (words_size_pre <= 100)) (PreH7 : (rows_well_formed_158 rows words_size_pre )) (PreH8 : (problem_158_pre_z rows )) (PreH9 : (0 <= i)) (PreH10 : (i <= words_size_pre)) (PreH11 : (0 <= best_idx_2)) (PreH12 : (best_idx_2 < words_size_pre)) (PreH13 : (0 <= maxu)) (PreH14 : (maxu <= 128)) (PreH15 : (0 <= unique)) (PreH16 : (unique <= 128)) (PreH17 : (best_prefix_state_158 rows i best_idx_2 maxu )) (PreH18 : (reset_prefix_state_158 128 seen_l )) ,
  (CharPtrArray2.full words_pre words_size_pre rows )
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
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (k: Z) (PreH1 : (k < 128)) (PreH2 : (0 <= words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= k)) (PreH7 : (k <= 128)) ,
  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (IntArray.undef_seg ( &( "seen" ) ) k 128 )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (k < 128) ” 
  &&  “ (0 <= words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg ( &( "seen" ) ) (k + 1 ) 128 )
  **  (IntArray.seg ( &( "seen" ) ) 0 k (zeros (k)) )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (PreH1 : (k < 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  “ (k < 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((( &( "seen" ) ) + (k * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) k 0 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
.

Definition find_max_partial_solve_wit_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (k: Z) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z)  __default__List_Z (PreH1 : (k >= 128)) (PreH2 : (0 < words_size_pre)) (PreH3 : (words_size_pre <= 100)) (PreH4 : (rows_well_formed_158 rows words_size_pre )) (PreH5 : (problem_158_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < words_size_pre)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < words_size_pre)) (PreH10 : (0 <= maxu)) (PreH11 : (maxu <= 128)) (PreH12 : (0 <= unique)) (PreH13 : (unique <= 128)) (PreH14 : (best_prefix_state_158 rows i best_idx maxu )) (PreH15 : (0 <= k)) (PreH16 : (k <= 128)) (PreH17 : (reset_prefix_state_158 k seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (reset_prefix_state_158 k seen_l ) ”
  &&  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_partial_solve_wit_5_pure := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (max: Z) (cur: Z) (cmp: Z) (best_idx: Z) (j: Z) (k: Z) (len: Z) (ch: Z) (i: Z) (maxu: Z) (unique: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique)) (PreH12 : (unique <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (cur <> 0)) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_5_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (cur: Z) (best_idx: Z) (i: Z) (maxu: Z) (unique: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (0 <= maxu)) (PreH10 : (maxu <= 128)) (PreH11 : (0 <= unique)) (PreH12 : (unique <= 128)) (PreH13 : (best_prefix_state_158 rows i best_idx maxu )) (PreH14 : (cur <> 0)) (PreH15 : (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 (zeros (128)) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition find_max_partial_solve_wit_5 := find_max_partial_solve_wit_5_pure -> find_max_partial_solve_wit_5_aux.

Definition find_max_partial_solve_wit_6 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (best_prefix_state_158 rows i best_idx maxu )) (PreH10 : (cur <> 0)) (PreH11 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (0 <= j)) (PreH13 : (j < len)) (PreH14 : (0 <= ch)) (PreH15 : (ch < 128)) (PreH16 : (0 <= unique)) (PreH17 : (unique <= 128)) (PreH18 : (0 <= maxu)) (PreH19 : (maxu <= 128)) (PreH20 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |-> (Znth ch seen_l 0))
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition find_max_partial_solve_wit_7 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (cur: Z) (len: Z) (j: Z) (ch: Z) (unique: Z) (PreH1 : ((Znth ch seen_l 0) = 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 < words_size_pre)) (PreH4 : (words_size_pre <= 100)) (PreH5 : (rows_well_formed_158 rows words_size_pre )) (PreH6 : (problem_158_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < words_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < words_size_pre)) (PreH11 : (best_prefix_state_158 rows i best_idx maxu )) (PreH12 : (cur <> 0)) (PreH13 : (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= j)) (PreH15 : (j < len)) (PreH16 : (0 <= ch)) (PreH17 : (ch < 128)) (PreH18 : (0 <= unique)) (PreH19 : (unique <= 128)) (PreH20 : (0 <= maxu)) (PreH21 : (maxu <= 128)) (PreH22 : (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique )) ,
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
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (len = (Zlength ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (count_scan_state_158 (Znth (i) (rows) ((@nil Z))) j seen_l unique ) ”
  &&  (((( &( "seen" ) ) + (ch * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) ch 0 128 seen_l )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre i cur rows )
  **  (((words_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition find_max_partial_solve_wit_8 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (i: Z) (best_idx: Z) (maxu: Z) (unique: Z) (cur: Z)  __default__List_Z (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (best_prefix_state_158 rows i best_idx maxu )) (PreH11 : (unique = maxu)) (PreH12 : (cur <> 0)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth best_idx rows __default__List_Z)))) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (i <> best_idx) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (unique = maxu) ” 
  &&  “ (cur <> 0) ”
  &&  (((words_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i words_pre words_size_pre best_idx row_ptr rows )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
.

Definition find_max_partial_solve_wit_9_pure := 
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (unique = maxu)) (PreH11 : (cur <> 0)) (PreH12 : (max <> 0)) ,
  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (words_size_pre <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (maxu >= INT_MIN)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (best_idx >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (words_size_pre >= INT_MIN)) (PreH12 : (cmp >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH15 : (0 < words_size_pre)) (PreH16 : (words_size_pre <= 100)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (0 <= i)) (PreH20 : (i < words_size_pre)) (PreH21 : (0 <= best_idx)) (PreH22 : (best_idx < words_size_pre)) (PreH23 : (i <> best_idx)) (PreH24 : (unique = maxu)) (PreH25 : (cur <> 0)) (PreH26 : (max <> 0)) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition find_max_partial_solve_wit_9_pure_split_goal_1 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (words_size_pre <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (maxu >= INT_MIN)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (best_idx >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (words_size_pre >= INT_MIN)) (PreH12 : (cmp >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH15 : (0 < words_size_pre)) (PreH16 : (words_size_pre <= 100)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (0 <= i)) (PreH20 : (i < words_size_pre)) (PreH21 : (0 <= best_idx)) (PreH22 : (best_idx < words_size_pre)) (PreH23 : (i <> best_idx)) (PreH24 : (unique = maxu)) (PreH25 : (cur <> 0)) (PreH26 : (max <> 0)) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ (valid_string (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_9_pure_split_goal_2 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (words_size_pre <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (maxu >= INT_MIN)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (best_idx >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (words_size_pre >= INT_MIN)) (PreH12 : (cmp >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH15 : (0 < words_size_pre)) (PreH16 : (words_size_pre <= 100)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (0 <= i)) (PreH20 : (i < words_size_pre)) (PreH21 : (0 <= best_idx)) (PreH22 : (best_idx < words_size_pre)) (PreH23 : (i <> best_idx)) (PreH24 : (unique = maxu)) (PreH25 : (cur <> 0)) (PreH26 : (max <> 0)) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ (valid_string (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition find_max_partial_solve_wit_9_pure_split_goal_3 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (words_size_pre <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (maxu >= INT_MIN)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (best_idx >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (words_size_pre >= INT_MIN)) (PreH12 : (cmp >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH15 : (0 < words_size_pre)) (PreH16 : (words_size_pre <= 100)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (0 <= i)) (PreH20 : (i < words_size_pre)) (PreH21 : (0 <= best_idx)) (PreH22 : (best_idx < words_size_pre)) (PreH23 : (i <> best_idx)) (PreH24 : (unique = maxu)) (PreH25 : (cur <> 0)) (PreH26 : (max <> 0)) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_9_pure_split_goal_4 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (cmp: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (maxu <= INT_MAX)) (PreH2 : (unique <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (words_size_pre <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (maxu >= INT_MIN)) (PreH8 : (unique >= INT_MIN)) (PreH9 : (best_idx >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (words_size_pre >= INT_MIN)) (PreH12 : (cmp >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH15 : (0 < words_size_pre)) (PreH16 : (words_size_pre <= 100)) (PreH17 : (rows_well_formed_158 rows words_size_pre )) (PreH18 : (problem_158_pre_z rows )) (PreH19 : (0 <= i)) (PreH20 : (i < words_size_pre)) (PreH21 : (0 <= best_idx)) (PreH22 : (best_idx < words_size_pre)) (PreH23 : (i <> best_idx)) (PreH24 : (unique = maxu)) (PreH25 : (cur <> 0)) (PreH26 : (max <> 0)) ,
  (CharArray.full max ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "max" ) )) # Ptr  |-> max)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "words" ) )) # Ptr  |-> words_pre)
  **  ((( &( "words_size" ) )) # Int  |-> words_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "unique" ) )) # Int  |-> unique)
  **  ((( &( "maxu" ) )) # Int  |-> maxu)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
|--
  “ ((string_length ((row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition find_max_partial_solve_wit_9_aux := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (max: Z) (i: Z) (best_idx: Z) (unique: Z) (maxu: Z) (cur: Z) (PreH1 : (0 < words_size_pre)) (PreH2 : (words_size_pre <= 100)) (PreH3 : (rows_well_formed_158 rows words_size_pre )) (PreH4 : (problem_158_pre_z rows )) (PreH5 : (0 <= i)) (PreH6 : (i < words_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < words_size_pre)) (PreH9 : (i <> best_idx)) (PreH10 : (unique = maxu)) (PreH11 : (cur <> 0)) (PreH12 : (max <> 0)) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
  **  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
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
  &&  “ (unique = maxu) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (max <> 0) ”
  &&  (store_string cur (row_payload_z_158 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string max (row_payload_z_158 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (char_ptr_array2_missing_two_158 words_pre words_size_pre i cur best_idx max rows )
.

Definition find_max_partial_solve_wit_9 := find_max_partial_solve_wit_9_pure -> find_max_partial_solve_wit_9_aux.

Definition find_max_partial_solve_wit_10 := 
forall (words_size_pre: Z) (words_pre: Z) (rows: (@list (@list Z))) (seen_l: (@list Z)) (unique: Z) (maxu: Z) (best_idx: Z) (i: Z) (k: Z)  __default__List_Z (PreH1 : (i >= words_size_pre)) (PreH2 : (0 <= k)) (PreH3 : (k <= 128)) (PreH4 : (0 < words_size_pre)) (PreH5 : (words_size_pre <= 100)) (PreH6 : (rows_well_formed_158 rows words_size_pre )) (PreH7 : (problem_158_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= words_size_pre)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < words_size_pre)) (PreH12 : (0 <= maxu)) (PreH13 : (maxu <= 128)) (PreH14 : (0 <= unique)) (PreH15 : (unique <= 128)) (PreH16 : (best_prefix_state_158 rows i best_idx maxu )) (PreH17 : (reset_prefix_state_158 128 seen_l )) ,
  (IntArray.full ( &( "seen" ) ) 128 seen_l )
  **  (CharPtrArray2.full words_pre words_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth best_idx rows __default__List_Z)))) ” 
  &&  “ (i >= words_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= 128) ” 
  &&  “ (0 < words_size_pre) ” 
  &&  “ (words_size_pre <= 100) ” 
  &&  “ (rows_well_formed_158 rows words_size_pre ) ” 
  &&  “ (problem_158_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= words_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < words_size_pre) ” 
  &&  “ (0 <= maxu) ” 
  &&  “ (maxu <= 128) ” 
  &&  “ (0 <= unique) ” 
  &&  “ (unique <= 128) ” 
  &&  “ (best_prefix_state_158 rows i best_idx maxu ) ” 
  &&  “ (reset_prefix_state_158 128 seen_l ) ”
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
