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
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH4 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (out <> 0)) (PreH12 : (plen = (string_length (prefix_l)))) (PreH13 : (output_size = (Zlength (output_rows)))) (PreH14 : (output_size = (Zlength (output_ptrs)))) (PreH15 : (0 <= strings_size_pre)) (PreH16 : (strings_size_pre <= 100)) (PreH17 : (rows_well_formed_29 rows strings_size_pre )) (PreH18 : (valid_string prefix_l )) (PreH19 : ((string_length (prefix_l)) < INT_MAX)) (PreH20 : (problem_29_pre_z rows )) (PreH21 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_prefix_safety_wit_7 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows)))) (PreH15 : (output_size = (Zlength (output_ptrs)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (PtrArray.seg data 0 output_size output_ptrs )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition filter_by_prefix_safety_wit_8 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows)))) (PreH15 : (output_size = (Zlength (output_ptrs)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (PtrArray.seg data 0 output_size output_ptrs )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition filter_by_prefix_safety_wit_9 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows)))) (PreH15 : (output_size = (Zlength (output_ptrs)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (PtrArray.seg data 0 output_size output_ptrs )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition filter_by_prefix_safety_wit_10 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows)))) (PreH15 : (output_size = (Zlength (output_ptrs)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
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
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval = (string_length (prefix_l))) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ (0 = (Zlength (output_ptrs))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l 0 output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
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
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval = (string_length (prefix_l))) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l 0 output_rows ) ”
  &&  emp
).

Definition filter_by_prefix_entail_wit_2_1 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows_2)))) (PreH15 : (output_size = (Zlength (output_ptrs_2)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_ptrs))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 (output_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows_2)))) (PreH15 : (output_size = (Zlength (output_ptrs_2)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_ptrs))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  (PtrArray.seg data 0 (output_size + 1 ) output_ptrs )
).

Definition filter_by_prefix_entail_wit_2_2 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows_2)))) (PreH15 : (output_size = (Zlength (output_ptrs_2)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows_2)))) (PreH15 : (output_size = (Zlength (output_ptrs_2)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  TT && emp 
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs_2))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l (i + 1 ) output_rows ) ”
  &&  emp
).

Definition filter_by_prefix_return_wit_1 := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data_2: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (out: Z) (output_size_2: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= output_size_2)) (PreH5 : (output_size_2 <= i)) (PreH6 : (out <> 0)) (PreH7 : (plen = (string_length (prefix_l)))) (PreH8 : (output_size_2 = (Zlength (output_rows_2)))) (PreH9 : (output_size_2 = (Zlength (output_ptrs_2)))) (PreH10 : (0 <= strings_size_pre)) (PreH11 : (strings_size_pre <= 100)) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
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
forall (strings_size_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data_2: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (plen: Z) (out: Z) (output_size_2: Z) (i: Z) (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= output_size_2)) (PreH6 : (output_size_2 <= i)) (PreH7 : (out <> 0)) (PreH8 : (plen = (string_length (prefix_l)))) (PreH9 : (output_size_2 = (Zlength (output_rows_2)))) (PreH10 : (output_size_2 = (Zlength (output_ptrs_2)))) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_29 rows strings_size_pre )) (PreH14 : (valid_string prefix_l )) (PreH15 : ((string_length (prefix_l)) < INT_MAX)) (PreH16 : (problem_29_pre_z rows )) (PreH17 : (filter_prefix_state_29 rows prefix_l i output_rows_2 )) ,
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
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (cmp_v: Z) (cur_v: Z) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= output_size)) (PreH5 : (output_size <= i)) (PreH6 : (out <> 0)) (PreH7 : (plen = (string_length (prefix_l)))) (PreH8 : (output_size = (Zlength (output_rows)))) (PreH9 : (output_size = (Zlength (output_ptrs)))) (PreH10 : (0 <= strings_size_pre)) (PreH11 : (strings_size_pre <= 100)) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ”
.

Definition filter_by_prefix_partial_solve_wit_4_aux := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= output_size)) (PreH5 : (output_size <= i)) (PreH6 : (out <> 0)) (PreH7 : (plen = (string_length (prefix_l)))) (PreH8 : (output_size = (Zlength (output_rows)))) (PreH9 : (output_size = (Zlength (output_ptrs)))) (PreH10 : (0 <= strings_size_pre)) (PreH11 : (strings_size_pre <= 100)) (PreH12 : (rows_well_formed_29 rows strings_size_pre )) (PreH13 : (valid_string prefix_l )) (PreH14 : ((string_length (prefix_l)) < INT_MAX)) (PreH15 : (problem_29_pre_z rows )) (PreH16 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string prefix_pre prefix_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (out <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
.

Definition filter_by_prefix_partial_solve_wit_4 := filter_by_prefix_partial_solve_wit_4_pure -> filter_by_prefix_partial_solve_wit_4_aux.

Definition filter_by_prefix_partial_solve_wit_5_pure := 
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (cmp_v: Z) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= i)) (PreH7 : (out <> 0)) (PreH8 : (plen = (string_length (prefix_l)))) (PreH9 : (output_size = (Zlength (output_rows)))) (PreH10 : (output_size = (Zlength (output_ptrs)))) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_29 rows strings_size_pre )) (PreH14 : (valid_string prefix_l )) (PreH15 : ((string_length (prefix_l)) < INT_MAX)) (PreH16 : (problem_29_pre_z rows )) (PreH17 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (valid_string prefix_l ) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= (string_length (prefix_l))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (cmp_v: Z) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (plen <= INT_MAX)) (PreH4 : (output_size <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (cmp_v >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (plen >= INT_MIN)) (PreH10 : (output_size >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= i)) (PreH17 : (i <= strings_size_pre)) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (out <> 0)) (PreH21 : (plen = (string_length (prefix_l)))) (PreH22 : (output_size = (Zlength (output_rows)))) (PreH23 : (output_size = (Zlength (output_ptrs)))) (PreH24 : (0 <= strings_size_pre)) (PreH25 : (strings_size_pre <= 100)) (PreH26 : (rows_well_formed_29 rows strings_size_pre )) (PreH27 : (valid_string prefix_l )) (PreH28 : ((string_length (prefix_l)) < INT_MAX)) (PreH29 : (problem_29_pre_z rows )) (PreH30 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= (string_length (prefix_l))) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= plen) ”
).

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_1 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (cmp_v: Z) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (plen <= INT_MAX)) (PreH4 : (output_size <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (cmp_v >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (plen >= INT_MIN)) (PreH10 : (output_size >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= i)) (PreH17 : (i <= strings_size_pre)) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (out <> 0)) (PreH21 : (plen = (string_length (prefix_l)))) (PreH22 : (output_size = (Zlength (output_rows)))) (PreH23 : (output_size = (Zlength (output_ptrs)))) (PreH24 : (0 <= strings_size_pre)) (PreH25 : (strings_size_pre <= 100)) (PreH26 : (rows_well_formed_29 rows strings_size_pre )) (PreH27 : (valid_string prefix_l )) (PreH28 : ((string_length (prefix_l)) < INT_MAX)) (PreH29 : (problem_29_pre_z rows )) (PreH30 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_2 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (cmp_v: Z) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (plen <= INT_MAX)) (PreH4 : (output_size <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (cmp_v >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (plen >= INT_MIN)) (PreH10 : (output_size >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= i)) (PreH17 : (i <= strings_size_pre)) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (out <> 0)) (PreH21 : (plen = (string_length (prefix_l)))) (PreH22 : (output_size = (Zlength (output_rows)))) (PreH23 : (output_size = (Zlength (output_ptrs)))) (PreH24 : (0 <= strings_size_pre)) (PreH25 : (strings_size_pre <= 100)) (PreH26 : (rows_well_formed_29 rows strings_size_pre )) (PreH27 : (valid_string prefix_l )) (PreH28 : ((string_length (prefix_l)) < INT_MAX)) (PreH29 : (problem_29_pre_z rows )) (PreH30 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= (string_length (prefix_l))) ”
.

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_3 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (cmp_v: Z) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (plen <= INT_MAX)) (PreH4 : (output_size <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (cmp_v >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (plen >= INT_MIN)) (PreH10 : (output_size >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= i)) (PreH17 : (i <= strings_size_pre)) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (out <> 0)) (PreH21 : (plen = (string_length (prefix_l)))) (PreH22 : (output_size = (Zlength (output_rows)))) (PreH23 : (output_size = (Zlength (output_ptrs)))) (PreH24 : (0 <= strings_size_pre)) (PreH25 : (strings_size_pre <= 100)) (PreH26 : (rows_well_formed_29 rows strings_size_pre )) (PreH27 : (valid_string prefix_l )) (PreH28 : ((string_length (prefix_l)) < INT_MAX)) (PreH29 : (problem_29_pre_z rows )) (PreH30 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition filter_by_prefix_partial_solve_wit_5_pure_split_goal_4 := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (cmp_v: Z) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (PreH1 : (cmp_v <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (plen <= INT_MAX)) (PreH4 : (output_size <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (cmp_v >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (plen >= INT_MIN)) (PreH10 : (output_size >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= i)) (PreH17 : (i <= strings_size_pre)) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (out <> 0)) (PreH21 : (plen = (string_length (prefix_l)))) (PreH22 : (output_size = (Zlength (output_rows)))) (PreH23 : (output_size = (Zlength (output_ptrs)))) (PreH24 : (0 <= strings_size_pre)) (PreH25 : (strings_size_pre <= 100)) (PreH26 : (rows_well_formed_29 rows strings_size_pre )) (PreH27 : (valid_string prefix_l )) (PreH28 : ((string_length (prefix_l)) < INT_MAX)) (PreH29 : (problem_29_pre_z rows )) (PreH30 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> cmp_v)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= plen) ”
.

Definition filter_by_prefix_partial_solve_wit_5_aux := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= i)) (PreH7 : (out <> 0)) (PreH8 : (plen = (string_length (prefix_l)))) (PreH9 : (output_size = (Zlength (output_rows)))) (PreH10 : (output_size = (Zlength (output_ptrs)))) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_29 rows strings_size_pre )) (PreH14 : (valid_string prefix_l )) (PreH15 : ((string_length (prefix_l)) < INT_MAX)) (PreH16 : (problem_29_pre_z rows )) (PreH17 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (valid_string prefix_l ) ” 
  &&  “ (0 <= plen) ” 
  &&  “ (plen < INT_MAX) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= (string_length (prefix_l))) ” 
  &&  “ (valid_string (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (out <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
.

Definition filter_by_prefix_partial_solve_wit_5 := filter_by_prefix_partial_solve_wit_5_pure -> filter_by_prefix_partial_solve_wit_5_aux.

Definition filter_by_prefix_partial_solve_wit_6_pure := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (out <> 0)) (PreH10 : (plen = (string_length (prefix_l)))) (PreH11 : (output_size = (Zlength (output_rows)))) (PreH12 : (output_size = (Zlength (output_ptrs)))) (PreH13 : (0 <= strings_size_pre)) (PreH14 : (strings_size_pre <= 100)) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ”
.

Definition filter_by_prefix_partial_solve_wit_6_aux := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH2 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= i)) (PreH9 : (out <> 0)) (PreH10 : (plen = (string_length (prefix_l)))) (PreH11 : (output_size = (Zlength (output_rows)))) (PreH12 : (output_size = (Zlength (output_ptrs)))) (PreH13 : (0 <= strings_size_pre)) (PreH14 : (strings_size_pre <= 100)) (PreH15 : (rows_well_formed_29 rows strings_size_pre )) (PreH16 : (valid_string prefix_l )) (PreH17 : ((string_length (prefix_l)) < INT_MAX)) (PreH18 : (problem_29_pre_z rows )) (PreH19 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string prefix_pre prefix_l )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (out <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
.

Definition filter_by_prefix_partial_solve_wit_6 := filter_by_prefix_partial_solve_wit_6_pure -> filter_by_prefix_partial_solve_wit_6_aux.

Definition filter_by_prefix_partial_solve_wit_7_pure := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows)))) (PreH15 : (output_size = (Zlength (output_ptrs)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "plen" ) )) # Int  |-> plen)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cmp" ) )) # Int  |-> retval)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size < strings_size_pre) ”
.

Definition filter_by_prefix_partial_solve_wit_7_aux := 
forall (prefix_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (prefix_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (plen: Z) (out: Z) (output_size: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval )) (PreH5 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (0 <= ((string_length (prefix_l)) + 1 ))) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (out <> 0)) (PreH13 : (plen = (string_length (prefix_l)))) (PreH14 : (output_size = (Zlength (output_rows)))) (PreH15 : (output_size = (Zlength (output_ptrs)))) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_29 rows strings_size_pre )) (PreH19 : (valid_string prefix_l )) (PreH20 : ((string_length (prefix_l)) < INT_MAX)) (PreH21 : (problem_29_pre_z rows )) (PreH22 : (filter_prefix_state_29 rows prefix_l i output_rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size < strings_size_pre) ” 
  &&  “ (retval = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (strncmp_result (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) prefix_l plen retval ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (prefix_l)) + 1 )) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (out <> 0) ” 
  &&  “ (plen = (string_length (prefix_l))) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_29 rows strings_size_pre ) ” 
  &&  “ (valid_string prefix_l ) ” 
  &&  “ ((string_length (prefix_l)) < INT_MAX) ” 
  &&  “ (problem_29_pre_z rows ) ” 
  &&  “ (filter_prefix_state_29 rows prefix_l i output_rows ) ”
  &&  (PtrArray.undef_seg data output_size strings_size_pre )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full prefix_pre ((string_length (prefix_l)) + 1 ) (c_string (prefix_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (PtrArray.seg data 0 output_size output_ptrs )
.

Definition filter_by_prefix_partial_solve_wit_7 := filter_by_prefix_partial_solve_wit_7_pure -> filter_by_prefix_partial_solve_wit_7_aux.

Definition filter_by_prefix_which_implies_wit_1 := 
(
forall (rows: (@list (@list Z))) (i: Z) (strings_size: Z) (strings: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size)) (PreH3 : (rows_well_formed_29 rows strings_size )) ,
  (CharPtrArray2.full strings strings_size rows )
|--
  EX (row_ptr: Z) ,
  (CharPtrArray2.missing_i strings strings_size i row_ptr rows )
  **  (((strings + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (rows: (@list (@list Z))) (i: Z) (strings_size: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size)) (PreH4 : (rows_well_formed_29 rows strings_size )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition filter_by_prefix_which_implies_wit_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (i: Z) (strings_size: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size)) (PreH4 : (rows_well_formed_29 rows strings_size )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition filter_by_prefix_which_implies_wit_2 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (strings_size: Z) (strings: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size)) (PreH3 : (rows_well_formed_29 rows strings_size )) ,
  (CharPtrArray2.missing_i strings strings_size i row_ptr rows )
  **  (((strings + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size) ”
  &&  (CharPtrArray2.full strings strings_size rows )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (strings_size: Z) (strings: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size)) (PreH4 : (rows_well_formed_29 rows strings_size )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings strings_size i row_ptr rows )
  **  (((strings + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings strings_size rows )
).

Definition filter_by_prefix_which_implies_wit_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (strings_size: Z) (strings: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size)) (PreH4 : (rows_well_formed_29 rows strings_size )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_29 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings strings_size i row_ptr rows )
  **  (((strings + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings strings_size rows )
.

Definition filter_by_prefix_which_implies_wit_3 := 
forall (output_size: Z) (strings_size: Z) (data: Z) (PreH1 : (0 <= output_size)) (PreH2 : (output_size < strings_size)) ,
  (PtrArray.undef_seg data output_size strings_size )
|--
  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size )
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
Axiom proof_of_filter_by_prefix_entail_wit_1 : filter_by_prefix_entail_wit_1.
Axiom proof_of_filter_by_prefix_entail_wit_2_1 : filter_by_prefix_entail_wit_2_1.
Axiom proof_of_filter_by_prefix_entail_wit_2_2 : filter_by_prefix_entail_wit_2_2.
Axiom proof_of_filter_by_prefix_return_wit_1 : filter_by_prefix_return_wit_1.
Axiom proof_of_filter_by_prefix_partial_solve_wit_1_pure : filter_by_prefix_partial_solve_wit_1_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_1 : filter_by_prefix_partial_solve_wit_1.
Axiom proof_of_filter_by_prefix_partial_solve_wit_2 : filter_by_prefix_partial_solve_wit_2.
Axiom proof_of_filter_by_prefix_partial_solve_wit_3_pure : filter_by_prefix_partial_solve_wit_3_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_3 : filter_by_prefix_partial_solve_wit_3.
Axiom proof_of_filter_by_prefix_partial_solve_wit_4_pure : filter_by_prefix_partial_solve_wit_4_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_4 : filter_by_prefix_partial_solve_wit_4.
Axiom proof_of_filter_by_prefix_partial_solve_wit_5_pure : filter_by_prefix_partial_solve_wit_5_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_5 : filter_by_prefix_partial_solve_wit_5.
Axiom proof_of_filter_by_prefix_partial_solve_wit_6_pure : filter_by_prefix_partial_solve_wit_6_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_6 : filter_by_prefix_partial_solve_wit_6.
Axiom proof_of_filter_by_prefix_partial_solve_wit_7_pure : filter_by_prefix_partial_solve_wit_7_pure.
Axiom proof_of_filter_by_prefix_partial_solve_wit_7 : filter_by_prefix_partial_solve_wit_7.
Axiom proof_of_filter_by_prefix_which_implies_wit_1 : filter_by_prefix_which_implies_wit_1.
Axiom proof_of_filter_by_prefix_which_implies_wit_2 : filter_by_prefix_which_implies_wit_2.
Axiom proof_of_filter_by_prefix_which_implies_wit_3 : filter_by_prefix_which_implies_wit_3.

End VC_Correct.
