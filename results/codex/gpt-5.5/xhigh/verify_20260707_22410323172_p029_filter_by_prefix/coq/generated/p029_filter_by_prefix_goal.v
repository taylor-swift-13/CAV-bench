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
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (cmp: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (plen = (string_length (prefix_l)))) (PreH4 : (0 <= plen)) (PreH5 : (plen < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= i)) (PreH10 : (output_size = (Zlength (output_rows)))) (PreH11 : (output_size = (Zlength (output_ptrs)))) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l i output_rows )) (PreH17 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH18 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH19 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH20 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH21 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_prefix_safety_wit_7 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (cmp: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH3 : (cmp = 0)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : (0 <= plen)) (PreH8 : (plen < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < strings_size_pre)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (output_size = (Zlength (output_rows)))) (PreH14 : (output_size = (Zlength (output_ptrs)))) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows )) (PreH20 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH21 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH22 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH23 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH24 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp )) ,
  (PtrArray.seg data 0 (output_size + 1 ) (app (output_ptrs) ((cons (row_ptr) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ) (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))) )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition filter_by_prefix_safety_wit_8 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (cmp: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH3 : (cmp = 0)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : (0 <= plen)) (PreH8 : (plen < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < strings_size_pre)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (output_size = (Zlength (output_rows)))) (PreH14 : (output_size = (Zlength (output_ptrs)))) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows )) (PreH20 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH21 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH22 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH23 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH24 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp )) ,
  (PtrArray.seg data 0 (output_size + 1 ) (app (output_ptrs) ((cons (row_ptr) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ) (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))) )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition filter_by_prefix_safety_wit_9 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur_v: Z) (cmp_v: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (plen = (string_length (prefix_l)))) (PreH4 : (0 <= plen)) (PreH5 : (plen < INT_MAX)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : ((i + 1 ) <= strings_size_pre)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= (i + 1 ))) (PreH10 : (output_size = (Zlength (output_rows)))) (PreH11 : (output_size = (Zlength (output_ptrs)))) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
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
  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval = (string_length (prefix_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ (0 = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l 0 output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (prefix_l)))) (PreH4 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_29 rows strings_size_pre )) (PreH8 : (valid_string prefix_l )) (PreH9 : ((string_length (prefix_l)) < INT_MAX)) (PreH10 : (problem_29_pre_z rows )) ,
  TT && emp 
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval = (string_length (prefix_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l 0 output_rows ) ”
  &&  emp
).

Definition filter_by_prefix_entail_wit_2 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_size: Z) (i: Z) (plen: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i < strings_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (plen = (string_length (prefix_l)))) (PreH5 : (0 <= plen)) (PreH6 : (plen < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (output_size = (Zlength (output_rows_2)))) (PreH12 : (output_size = (Zlength (output_ptrs_2)))) (PreH13 : (rows_well_formed_29 rows strings_size_pre )) (PreH14 : (valid_string prefix_l )) (PreH15 : ((string_length (prefix_l)) < INT_MAX)) (PreH16 : (problem_29_pre_z rows )) (PreH17 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (row_ptr: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ” 
  &&  “ ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z)))))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_size: Z) (i: Z) (plen: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : (0 <= plen)) (PreH8 : (plen < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (output_size = (Zlength (output_rows_2)))) (PreH14 : (output_size = (Zlength (output_ptrs_2)))) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  TT && emp 
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs_2))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ” 
  &&  “ ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z)))))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ”
  &&  emp
).

Definition filter_by_prefix_entail_wit_3 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (plen = (string_length (prefix_l)))) (PreH4 : (0 <= plen)) (PreH5 : (plen < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= i)) (PreH10 : (output_size = (Zlength (output_rows_2)))) (PreH11 : (output_size = (Zlength (output_ptrs_2)))) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) (PreH17 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH18 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH19 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH20 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ” 
  &&  “ ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z)))))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (plen = (string_length (prefix_l)))) (PreH6 : (0 <= plen)) (PreH7 : (plen < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_rows_2)))) (PreH13 : (output_size = (Zlength (output_ptrs_2)))) (PreH14 : (rows_well_formed_29 rows strings_size_pre )) (PreH15 : (valid_string prefix_l )) (PreH16 : ((string_length (prefix_l)) < INT_MAX)) (PreH17 : (problem_29_pre_z rows )) (PreH18 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) (PreH19 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH20 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH21 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH22 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) ,
  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs_2))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ” 
  &&  “ ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z)))))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ) (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))) )
).

Definition filter_by_prefix_entail_wit_4 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (retval: Z)  __default__List_Z (PreH1 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen retval )) (PreH2 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : (0 <= plen)) (PreH8 : (plen < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < strings_size_pre)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (output_size = (Zlength (output_rows_2)))) (PreH14 : (output_size = (Zlength (output_ptrs_2)))) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) (PreH20 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH21 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH22 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH23 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) ,
  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ” 
  &&  “ ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z)))))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ” 
  &&  “ (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen retval ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
.

Definition filter_by_prefix_entail_wit_5_1 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (cmp: Z)  __default__List_Z (PreH1 : (cmp <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (plen = (string_length (prefix_l)))) (PreH5 : (0 <= plen)) (PreH6 : (plen < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (output_size = (Zlength (output_rows_2)))) (PreH12 : (output_size = (Zlength (output_ptrs_2)))) (PreH13 : (rows_well_formed_29 rows strings_size_pre )) (PreH14 : (valid_string prefix_l )) (PreH15 : ((string_length (prefix_l)) < INT_MAX)) (PreH16 : (problem_29_pre_z rows )) (PreH17 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) (PreH18 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH19 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH20 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH21 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH22 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (cmp: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH3 : (cmp <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : (0 <= plen)) (PreH8 : (plen < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < strings_size_pre)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (output_size = (Zlength (output_rows_2)))) (PreH14 : (output_size = (Zlength (output_ptrs_2)))) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) (PreH20 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH21 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH22 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH23 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH24 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ) (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs_2))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition filter_by_prefix_entail_wit_5_2 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (cmp: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH3 : (cmp = 0)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : (0 <= plen)) (PreH8 : (plen < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < strings_size_pre)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (output_size = (Zlength (output_rows_2)))) (PreH14 : (output_size = (Zlength (output_ptrs_2)))) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) (PreH20 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH21 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH22 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH23 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH24 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp )) ,
  (PtrArray.seg data 0 (output_size + 1 ) (app (output_ptrs_2) ((cons (row_ptr) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ) (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 (output_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (cmp: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH3 : (cmp = 0)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (plen = (string_length (prefix_l)))) (PreH7 : (0 <= plen)) (PreH8 : (plen < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < strings_size_pre)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (output_size = (Zlength (output_rows_2)))) (PreH14 : (output_size = (Zlength (output_ptrs_2)))) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) (PreH20 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH21 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH22 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH23 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH24 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ) (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((output_size + 1 ) = (Zlength ((app (output_ptrs_2) ((cons (row_ptr) ((@nil Z)))))))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition filter_by_prefix_entail_wit_6 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (plen = (string_length (prefix_l)))) (PreH4 : (0 <= plen)) (PreH5 : (plen < INT_MAX)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : ((i + 1 ) <= strings_size_pre)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= (i + 1 ))) (PreH10 : (output_size = (Zlength (output_rows_2)))) (PreH11 : (output_size = (Zlength (output_ptrs_2)))) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
.

Definition filter_by_prefix_entail_wit_7 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_size: Z) (i: Z) (plen: Z) (data: Z) (out: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (plen = (string_length (prefix_l)))) (PreH5 : (0 <= plen)) (PreH6 : (plen < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (output_size = (Zlength (output_rows_2)))) (PreH12 : (output_size = (Zlength (output_ptrs_2)))) (PreH13 : (rows_well_formed_29 rows strings_size_pre )) (PreH14 : (valid_string prefix_l )) (PreH15 : ((string_length (prefix_l)) < INT_MAX)) (PreH16 : (problem_29_pre_z rows )) (PreH17 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= strings_size_pre) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l strings_size_pre output_rows ) ” 
  &&  “ (problem_29_spec_z rows prefix_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_size: Z) (i: Z) (plen: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (plen = (string_length (prefix_l)))) (PreH6 : (0 <= plen)) (PreH7 : (plen < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_rows_2)))) (PreH13 : (output_size = (Zlength (output_ptrs_2)))) (PreH14 : (rows_well_formed_29 rows strings_size_pre )) (PreH15 : (valid_string prefix_l )) (PreH16 : ((string_length (prefix_l)) < INT_MAX)) (PreH17 : (problem_29_pre_z rows )) (PreH18 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  TT && emp 
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= strings_size_pre) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs_2))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l strings_size_pre output_rows ) ” 
  &&  “ (problem_29_spec_z rows prefix_l output_rows ) ”
  &&  emp
).

Definition filter_by_prefix_entail_wit_8 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (plen: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (plen = (string_length (prefix_l)))) (PreH4 : (0 <= output_size)) (PreH5 : (output_size <= strings_size_pre)) (PreH6 : (output_size = (Zlength (output_rows_2)))) (PreH7 : (output_size = (Zlength (output_ptrs_2)))) (PreH8 : (rows_well_formed_29 rows strings_size_pre )) (PreH9 : (valid_string prefix_l )) (PreH10 : ((string_length (prefix_l)) < INT_MAX)) (PreH11 : (problem_29_pre_z rows )) (PreH12 : (filter_prefix_state_29 rows prefix_l strings_size_pre output_rows_2 )) (PreH13 : (problem_29_spec_z rows prefix_l output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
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
.

Definition filter_by_prefix_return_wit_1 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data_2: Z) (plen: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (plen = (string_length (prefix_l)))) (PreH4 : (0 <= output_size_2)) (PreH5 : (output_size_2 <= strings_size_pre)) (PreH6 : (output_size_2 = (Zlength (output_rows_2)))) (PreH7 : (output_size_2 = (Zlength (output_ptrs_2)))) (PreH8 : (problem_29_spec_z rows prefix_l output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data_2 0 output_size_2 output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 output_size_2 strings_size_pre )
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
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data_2: Z) (plen: Z) (output_size_2: Z) (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (plen = (string_length (prefix_l)))) (PreH5 : (0 <= output_size_2)) (PreH6 : (output_size_2 <= strings_size_pre)) (PreH7 : (output_size_2 = (Zlength (output_rows_2)))) (PreH8 : (output_size_2 = (Zlength (output_ptrs_2)))) (PreH9 : (problem_29_spec_z rows prefix_l output_rows_2 )) ,
  (PtrArray.seg data_2 0 output_size_2 output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 output_size_2 strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (output_size_2 = (Zlength (output_rows))) ” 
  &&  “ (output_size_2 = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= strings_size_pre) ” 
  &&  “ ((Zlength (output_rows)) = (Zlength (output_ptrs))) ” 
  &&  “ (problem_29_spec_z rows prefix_l output_rows ) ”
  &&  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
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

Definition filter_by_prefix_partial_solve_wit_4_pure := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (cmp_v: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (plen = (string_length (prefix_l)))) (PreH4 : (0 <= plen)) (PreH5 : (plen < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= i)) (PreH10 : (output_size = (Zlength (output_rows)))) (PreH11 : (output_size = (Zlength (output_ptrs)))) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l i output_rows )) (PreH17 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH18 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH19 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH20 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ”
.

Definition filter_by_prefix_partial_solve_wit_4_aux := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (plen = (string_length (prefix_l)))) (PreH4 : (0 <= plen)) (PreH5 : (plen < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= i)) (PreH10 : (output_size = (Zlength (output_rows)))) (PreH11 : (output_size = (Zlength (output_ptrs)))) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l i output_rows )) (PreH17 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH18 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH19 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH20 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ” 
  &&  “ ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z)))))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ”
  &&  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
.

Definition filter_by_prefix_partial_solve_wit_4 := filter_by_prefix_partial_solve_wit_4_pure -> filter_by_prefix_partial_solve_wit_4_aux.

Definition filter_by_prefix_partial_solve_wit_5 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out: Z) (data: Z) (plen: Z) (i: Z) (output_size: Z) (cmp: Z)  __default__List_Z (PreH1 : (cmp = 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (plen = (string_length (prefix_l)))) (PreH5 : (0 <= plen)) (PreH6 : (plen < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (output_size = (Zlength (output_rows)))) (PreH12 : (output_size = (Zlength (output_ptrs)))) (PreH13 : (rows_well_formed_29 rows strings_size_pre )) (PreH14 : (valid_string prefix_l )) (PreH15 : ((string_length (prefix_l)) < INT_MAX)) (PreH16 : (problem_29_pre_z rows )) (PreH17 : (filter_prefix_state_29 rows prefix_l i output_rows )) (PreH18 : ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))))) (PreH19 : (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) )) (PreH20 : ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX)) (PreH21 : ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ))) (PreH22 : (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth i rows __default__List_Z))) )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ” 
  &&  “ (cmp = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ” 
  &&  “ ((Znth i rows __default__List_Z) = (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z)))))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth i rows __default__List_Z))) ) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth i rows __default__List_Z))) = ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 )) ” 
  &&  “ (strncmp_result (row_payload_z_29 ((Znth i rows __default__List_Z))) prefix_l plen cmp ) ”
  &&  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth i rows __default__List_Z))))) + 1 ) (c_string ((row_payload_z_29 ((Znth i rows __default__List_Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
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
Axiom proof_of_filter_by_prefix_entail_wit_1 : filter_by_prefix_entail_wit_1.
Axiom proof_of_filter_by_prefix_entail_wit_2 : filter_by_prefix_entail_wit_2.
Axiom proof_of_filter_by_prefix_entail_wit_3 : filter_by_prefix_entail_wit_3.
Axiom proof_of_filter_by_prefix_entail_wit_4 : filter_by_prefix_entail_wit_4.
Axiom proof_of_filter_by_prefix_entail_wit_5_1 : filter_by_prefix_entail_wit_5_1.
Axiom proof_of_filter_by_prefix_entail_wit_5_2 : filter_by_prefix_entail_wit_5_2.
Axiom proof_of_filter_by_prefix_entail_wit_6 : filter_by_prefix_entail_wit_6.
Axiom proof_of_filter_by_prefix_entail_wit_7 : filter_by_prefix_entail_wit_7.
Axiom proof_of_filter_by_prefix_entail_wit_8 : filter_by_prefix_entail_wit_8.
Axiom proof_of_filter_by_prefix_return_wit_1 : filter_by_prefix_return_wit_1.
Axiom proof_of_filter_by_prefix_partial_solve_wit_1_pure : filter_by_prefix_partial_solve_wit_1_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_1 : filter_by_prefix_partial_solve_wit_1.
Axiom proof_of_filter_by_prefix_partial_solve_wit_2 : filter_by_prefix_partial_solve_wit_2.
Axiom proof_of_filter_by_prefix_partial_solve_wit_3_pure : filter_by_prefix_partial_solve_wit_3_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_3 : filter_by_prefix_partial_solve_wit_3.
Axiom proof_of_filter_by_prefix_partial_solve_wit_4_pure : filter_by_prefix_partial_solve_wit_4_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_4 : filter_by_prefix_partial_solve_wit_4.
Axiom proof_of_filter_by_prefix_partial_solve_wit_5 : filter_by_prefix_partial_solve_wit_5.

End VC_Correct.
