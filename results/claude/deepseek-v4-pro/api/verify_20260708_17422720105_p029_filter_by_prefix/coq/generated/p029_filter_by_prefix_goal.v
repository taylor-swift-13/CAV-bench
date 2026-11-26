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
Require Import p029_filter_by_prefix.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function filter_by_prefix -----*)

Definition filter_by_prefix_safety_wit_1 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (prefix_l)))) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_29 rows strings_size_pre )) (PreH7 : (valid_string prefix_l )) (PreH8 : ((string_length (prefix_l)) < INT_MAX)) (PreH9 : (problem_29_pre_z rows )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "plen" ) )) # Int  |-> retval)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_prefix_safety_wit_2 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (prefix_l)))) (PreH4 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_29 rows strings_size_pre )) (PreH8 : (valid_string prefix_l )) (PreH9 : ((string_length (prefix_l)) < INT_MAX)) (PreH10 : (problem_29_pre_z rows )) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 strings_size_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "plen" ) )) # Int  |-> retval)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_prefix_safety_wit_3 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (prefix_l)))) (PreH4 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_29 rows strings_size_pre )) (PreH8 : (valid_string prefix_l )) (PreH9 : ((string_length (prefix_l)) < INT_MAX)) (PreH10 : (problem_29_pre_z rows )) ,
  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 strings_size_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "plen" ) )) # Int  |-> retval)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_prefix_safety_wit_4 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (prefix_l)))) (PreH4 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_29 rows strings_size_pre )) (PreH8 : (valid_string prefix_l )) (PreH9 : ((string_length (prefix_l)) < INT_MAX)) (PreH10 : (problem_29_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 strings_size_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "plen" ) )) # Int  |-> retval)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_prefix_safety_wit_5 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (prefix_l)))) (PreH4 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_29 rows strings_size_pre )) (PreH8 : (valid_string prefix_l )) (PreH9 : ((string_length (prefix_l)) < INT_MAX)) (PreH10 : (problem_29_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "cmp" ) )) # Int  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 strings_size_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "plen" ) )) # Int  |-> retval)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_prefix_safety_wit_6 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH2 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (plen = (string_length (prefix_l)))) (PreH9 : ((Zlength (output_rows)) = output_size)) (PreH10 : ((Zlength (output_ptrs)) = output_size)) (PreH11 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (store_string cur_v (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_prefix_safety_wit_7 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows)) = output_size)) (PreH11 : ((Zlength (output_ptrs)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (PtrArray.seg data 0 (output_size + 1 ) (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition filter_by_prefix_safety_wit_8 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows)) = output_size)) (PreH11 : ((Zlength (output_ptrs)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (PtrArray.seg data 0 (output_size + 1 ) (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition filter_by_prefix_safety_wit_9 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows)) = output_size)) (PreH11 : ((Zlength (output_ptrs)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (PtrArray.seg data 0 (output_size + 1 ) (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition filter_by_prefix_safety_wit_10 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows)) = output_size)) (PreH11 : ((Zlength (output_ptrs)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (PtrArray.seg data 0 (output_size + 1 ) (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition filter_by_prefix_safety_wit_11 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows)) = output_size)) (PreH11 : ((Zlength (output_ptrs)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (store_string cur_v (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition filter_by_prefix_safety_wit_12 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows)) = output_size)) (PreH11 : ((Zlength (output_ptrs)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (store_string cur_v (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition filter_by_prefix_entail_wit_1 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (prefix_l)))) (PreH4 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_29 rows strings_size_pre )) (PreH8 : (valid_string prefix_l )) (PreH9 : ((string_length (prefix_l)) < INT_MAX)) (PreH10 : (problem_29_pre_z rows )) ,
  (PtrArray.undef_full retval_3 strings_size_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (retval = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l 0 output_rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (prefix_l)))) (PreH4 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_29 rows strings_size_pre )) (PreH8 : (valid_string prefix_l )) (PreH9 : ((string_length (prefix_l)) < INT_MAX)) (PreH10 : (problem_29_pre_z rows )) ,
  TT && emp 
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (retval = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l 0 output_rows ) ”
  &&  emp
).

Definition filter_by_prefix_entail_wit_2 := 
(
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (out: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (output_size: Z) (strings_size: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (plen = (string_length (prefix_l)))) (PreH9 : ((Zlength (output_rows_2)) = output_size)) (PreH10 : ((Zlength (output_ptrs_2)) = output_size)) (PreH11 : (out <> 0)) (PreH12 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (CharPtrArray2.full strings_pre strings_size rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = output_size) ” 
  &&  “ ((Zlength (output_ptrs)) = output_size) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
) \/
(
forall (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (out: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (output_size: Z) (strings_size: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (output_size <= INT_MAX)) (PreH2 : (output_size >= INT_MIN)) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH5 : (i < strings_size)) (PreH6 : (0 <= i)) (PreH7 : (i <= strings_size)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= i)) (PreH10 : (plen = (string_length (prefix_l)))) (PreH11 : ((Zlength (output_rows_2)) = output_size)) (PreH12 : ((Zlength (output_ptrs_2)) = output_size)) (PreH13 : (out <> 0)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size i row_ptr_2 rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (row_ptr = row_ptr_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = output_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = output_size) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size i row_ptr rows )
).

Definition filter_by_prefix_entail_wit_3_1 := 
(
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows_2)) = output_size)) (PreH11 : ((Zlength (output_ptrs_2)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (PtrArray.seg data 0 (output_size + 1 ) (app (output_ptrs_2) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
|--
  EX (out: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = (output_size + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (output_size + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.full strings_pre strings_size rows )
  **  (store_string prefix_pre prefix_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (output_size + 1 ))
  **  (PtrArray.seg data 0 (output_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size )
) \/
(
forall (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows_2)) = output_size)) (PreH11 : ((Zlength (output_ptrs_2)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
|--
  EX (out: Z)  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = (output_size + 1 )) ” 
  &&  “ ((Zlength ((app (output_ptrs_2) ((cons (cur_v) ((@nil Z))))))) = (output_size + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.full strings_pre strings_size rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (output_size + 1 ))
).

Definition filter_by_prefix_entail_wit_3_2 := 
(
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows_2)) = output_size)) (PreH11 : ((Zlength (output_ptrs_2)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (store_string cur_v (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  EX (out: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = output_size) ” 
  &&  “ ((Zlength (output_ptrs)) = output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.full strings_pre strings_size rows )
  **  (store_string prefix_pre prefix_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
) \/
(
forall (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows_2)) = output_size)) (PreH11 : ((Zlength (output_ptrs_2)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
|--
  EX (out: Z)  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = output_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.full strings_pre strings_size rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
).

Definition filter_by_prefix_return_wit_1 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data_2: Z) (out: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (output_size_2: Z) (strings_size: Z) (i: Z) (PreH1 : (i >= strings_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size)) (PreH4 : (0 <= output_size_2)) (PreH5 : (output_size_2 <= i)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : ((Zlength (output_rows_2)) = output_size_2)) (PreH8 : ((Zlength (output_ptrs_2)) = output_size_2)) (PreH9 : (out <> 0)) (PreH10 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (CharPtrArray2.full strings_pre strings_size rows )
  **  (store_string prefix_pre prefix_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (PtrArray.seg data_2 0 output_size_2 output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 output_size_2 strings_size )
|--
  EX (data: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= strings_size_pre) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (problem_29_spec_z rows prefix_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data_2: Z) (out: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (output_size_2: Z) (strings_size: Z) (i: Z) (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (i >= strings_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size)) (PreH5 : (0 <= output_size_2)) (PreH6 : (output_size_2 <= i)) (PreH7 : (plen = (string_length (prefix_l)))) (PreH8 : ((Zlength (output_rows_2)) = output_size_2)) (PreH9 : ((Zlength (output_ptrs_2)) = output_size_2)) (PreH10 : (out <> 0)) (PreH11 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (CharPtrArray2.full strings_pre strings_size rows )
  **  (PtrArray.seg data_2 0 output_size_2 output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 output_size_2 strings_size )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (output_size_2 = (Zlength (output_rows))) ” 
  &&  “ (output_size_2 = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= strings_size_pre) ” 
  &&  “ ((Zlength (output_rows)) = (Zlength (output_ptrs))) ” 
  &&  “ (problem_29_spec_z rows prefix_l output_rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) strings_size_pre )
).

Definition filter_by_prefix_partial_solve_wit_1_pure := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_29 rows strings_size_pre )) (PreH4 : (valid_string prefix_l )) (PreH5 : ((string_length (prefix_l)) < INT_MAX)) (PreH6 : (problem_29_pre_z rows )) ,
  ((( &( "plen" ) )) # Int  |->_)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
|--
  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ”
.

Definition filter_by_prefix_partial_solve_wit_1_aux := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_29 rows strings_size_pre )) (PreH4 : (valid_string prefix_l )) (PreH5 : ((string_length (prefix_l)) < INT_MAX)) (PreH6 : (problem_29_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
|--
  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ”
  &&  (store_string prefix_pre prefix_l )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition filter_by_prefix_partial_solve_wit_1 := filter_by_prefix_partial_solve_wit_1_pure -> filter_by_prefix_partial_solve_wit_1_aux.

Definition filter_by_prefix_partial_solve_wit_2 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (PreH1 : (retval = (string_length (prefix_l)))) (PreH2 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_29 rows strings_size_pre )) (PreH6 : (valid_string prefix_l )) (PreH7 : ((string_length (prefix_l)) < INT_MAX)) (PreH8 : (problem_29_pre_z rows )) ,
  (store_string prefix_pre prefix_l )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (retval = (string_length (prefix_l))) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ”
  &&  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition filter_by_prefix_partial_solve_wit_3_pure := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (prefix_l)))) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_29 rows strings_size_pre )) (PreH7 : (valid_string prefix_l )) (PreH8 : ((string_length (prefix_l)) < INT_MAX)) (PreH9 : (problem_29_pre_z rows )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "plen" ) )) # Int  |-> retval)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ”
.

Definition filter_by_prefix_partial_solve_wit_3_aux := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (prefix_l)))) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_29 rows strings_size_pre )) (PreH7 : (valid_string prefix_l )) (PreH8 : ((string_length (prefix_l)) < INT_MAX)) (PreH9 : (problem_29_pre_z rows )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval = (string_length (prefix_l))) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition filter_by_prefix_partial_solve_wit_3 := filter_by_prefix_partial_solve_wit_3_pure -> filter_by_prefix_partial_solve_wit_3_aux.

Definition filter_by_prefix_partial_solve_wit_4 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (out: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (output_size: Z) (strings_size: Z) (i: Z)  __default__List_Z (PreH1 : (i < strings_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size)) (PreH4 : (0 <= output_size)) (PreH5 : (output_size <= i)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : ((Zlength (output_rows)) = output_size)) (PreH8 : ((Zlength (output_ptrs)) = output_size)) (PreH9 : (out <> 0)) (PreH10 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharPtrArray2.full strings_pre strings_size rows )
  **  (store_string prefix_pre prefix_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  EX (row_ptr: Z) ,
  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < strings_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = output_size) ” 
  &&  “ ((Zlength (output_ptrs)) = output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size i row_ptr rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
.

Definition filter_by_prefix_partial_solve_wit_5_pure := 
(
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size)) (PreH3 : (0 <= output_size)) (PreH4 : (output_size <= i)) (PreH5 : (plen = (string_length (prefix_l)))) (PreH6 : ((Zlength (output_rows)) = output_size)) (PreH7 : ((Zlength (output_ptrs)) = output_size)) (PreH8 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH10 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (0 <= (string_length (prefix_l))) ” 
  &&  “ (valid_string prefix_l ) ”
) \/
(
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (plen <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (strings_size <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (cmp_v >= INT_MIN)) (PreH7 : (plen >= INT_MIN)) (PreH8 : (output_size >= INT_MIN)) (PreH9 : (strings_size >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (plen = (string_length (prefix_l)))) (PreH18 : ((Zlength (output_rows)) = output_size)) (PreH19 : ((Zlength (output_ptrs)) = output_size)) (PreH20 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (valid_string prefix_l ) ” 
  &&  “ (0 <= (string_length (prefix_l))) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= plen) ”
).

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_1 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (plen <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (strings_size <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (cmp_v >= INT_MIN)) (PreH7 : (plen >= INT_MIN)) (PreH8 : (output_size >= INT_MIN)) (PreH9 : (strings_size >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (plen = (string_length (prefix_l)))) (PreH18 : ((Zlength (output_rows)) = output_size)) (PreH19 : ((Zlength (output_ptrs)) = output_size)) (PreH20 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (valid_string prefix_l ) ”
.

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_2 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (plen <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (strings_size <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (cmp_v >= INT_MIN)) (PreH7 : (plen >= INT_MIN)) (PreH8 : (output_size >= INT_MIN)) (PreH9 : (strings_size >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (plen = (string_length (prefix_l)))) (PreH18 : ((Zlength (output_rows)) = output_size)) (PreH19 : ((Zlength (output_ptrs)) = output_size)) (PreH20 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (0 <= (string_length (prefix_l))) ”
.

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_3 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (plen <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (strings_size <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (cmp_v >= INT_MIN)) (PreH7 : (plen >= INT_MIN)) (PreH8 : (output_size >= INT_MIN)) (PreH9 : (strings_size >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (plen = (string_length (prefix_l)))) (PreH18 : ((Zlength (output_rows)) = output_size)) (PreH19 : ((Zlength (output_ptrs)) = output_size)) (PreH20 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ ((string_length (prefix_l)) < INT_MAX) ”
.

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_4 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (plen <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (strings_size <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (cmp_v >= INT_MIN)) (PreH7 : (plen >= INT_MIN)) (PreH8 : (output_size >= INT_MIN)) (PreH9 : (strings_size >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (plen = (string_length (prefix_l)))) (PreH18 : ((Zlength (output_rows)) = output_size)) (PreH19 : ((Zlength (output_ptrs)) = output_size)) (PreH20 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ ((string_length (prefix_l)) < INT_MAX) ”
.

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_5 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (plen <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (strings_size <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (cmp_v >= INT_MIN)) (PreH7 : (plen >= INT_MIN)) (PreH8 : (output_size >= INT_MIN)) (PreH9 : (strings_size >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (plen = (string_length (prefix_l)))) (PreH18 : ((Zlength (output_rows)) = output_size)) (PreH19 : ((Zlength (output_ptrs)) = output_size)) (PreH20 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (plen < INT_MAX) ”
.

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_6 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (plen <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (strings_size <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (cmp_v >= INT_MIN)) (PreH7 : (plen >= INT_MIN)) (PreH8 : (output_size >= INT_MIN)) (PreH9 : (strings_size >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH12 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (plen = (string_length (prefix_l)))) (PreH18 : ((Zlength (output_rows)) = output_size)) (PreH19 : ((Zlength (output_ptrs)) = output_size)) (PreH20 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (0 <= plen) ”
.

Definition filter_by_prefix_partial_solve_wit_5_aux := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size)) (PreH3 : (0 <= output_size)) (PreH4 : (output_size <= i)) (PreH5 : (plen = (string_length (prefix_l)))) (PreH6 : ((Zlength (output_rows)) = output_size)) (PreH7 : ((Zlength (output_ptrs)) = output_size)) (PreH8 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH10 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (0 <= (string_length (prefix_l))) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = output_size) ” 
  &&  “ ((Zlength (output_ptrs)) = output_size) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (store_string cur_v (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
.

Definition filter_by_prefix_partial_solve_wit_5 := filter_by_prefix_partial_solve_wit_5_pure -> filter_by_prefix_partial_solve_wit_5_aux.

Definition filter_by_prefix_partial_solve_wit_6 := 
forall (prefix_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (i: Z) (strings_size: Z) (output_size: Z) (plen: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (plen = (string_length (prefix_l)))) (PreH10 : ((Zlength (output_rows)) = output_size)) (PreH11 : ((Zlength (output_ptrs)) = output_size)) (PreH12 : (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (store_string cur_v (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size )
|--
  “ (retval = 0) ” 
  &&  “ (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval ) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((Zlength (output_rows)) = output_size) ” 
  &&  “ ((Zlength (output_ptrs)) = output_size) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full cur_v ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size i cur_v rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_filter_by_prefix_safety_wit_1 : filter_by_prefix_safety_wit_1.
Axiom proof_of_filter_by_prefix_safety_wit_2 : filter_by_prefix_safety_wit_2.
Axiom proof_of_filter_by_prefix_safety_wit_3 : filter_by_prefix_safety_wit_3.
Axiom proof_of_filter_by_prefix_safety_wit_4 : filter_by_prefix_safety_wit_4.
Axiom proof_of_filter_by_prefix_safety_wit_5 : filter_by_prefix_safety_wit_5.
Axiom proof_of_filter_by_prefix_safety_wit_6 : filter_by_prefix_safety_wit_6.
Axiom proof_of_filter_by_prefix_safety_wit_7 : filter_by_prefix_safety_wit_7.
Axiom proof_of_filter_by_prefix_safety_wit_8 : filter_by_prefix_safety_wit_8.
Axiom proof_of_filter_by_prefix_safety_wit_9 : filter_by_prefix_safety_wit_9.
Axiom proof_of_filter_by_prefix_safety_wit_10 : filter_by_prefix_safety_wit_10.
Axiom proof_of_filter_by_prefix_safety_wit_11 : filter_by_prefix_safety_wit_11.
Axiom proof_of_filter_by_prefix_safety_wit_12 : filter_by_prefix_safety_wit_12.
Axiom proof_of_filter_by_prefix_entail_wit_1 : filter_by_prefix_entail_wit_1.
Axiom proof_of_filter_by_prefix_entail_wit_2 : filter_by_prefix_entail_wit_2.
Axiom proof_of_filter_by_prefix_entail_wit_3_1 : filter_by_prefix_entail_wit_3_1.
Axiom proof_of_filter_by_prefix_entail_wit_3_2 : filter_by_prefix_entail_wit_3_2.
Axiom proof_of_filter_by_prefix_return_wit_1 : filter_by_prefix_return_wit_1.
Axiom proof_of_filter_by_prefix_partial_solve_wit_1_pure : filter_by_prefix_partial_solve_wit_1_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_1 : filter_by_prefix_partial_solve_wit_1.
Axiom proof_of_filter_by_prefix_partial_solve_wit_2 : filter_by_prefix_partial_solve_wit_2.
Axiom proof_of_filter_by_prefix_partial_solve_wit_3_pure : filter_by_prefix_partial_solve_wit_3_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_3 : filter_by_prefix_partial_solve_wit_3.
Axiom proof_of_filter_by_prefix_partial_solve_wit_4 : filter_by_prefix_partial_solve_wit_4.
Axiom proof_of_filter_by_prefix_partial_solve_wit_5_pure : filter_by_prefix_partial_solve_wit_5_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_5 : filter_by_prefix_partial_solve_wit_5.
Axiom proof_of_filter_by_prefix_partial_solve_wit_6 : filter_by_prefix_partial_solve_wit_6.

End VC_Correct.
