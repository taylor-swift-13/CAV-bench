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
Require Import p007_filter_by_substring.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function filter_by_substring -----*)

Definition filter_by_substring_safety_wit_1 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_7 rows strings_size_pre )) (PreH6 : (valid_string substring_l )) (PreH7 : ((string_length (substring_l)) < INT_MAX)) (PreH8 : (problem_7_pre_z rows )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_substring_safety_wit_2 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (problem_7_pre_z rows )) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 strings_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_substring_safety_wit_3 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (problem_7_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 strings_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_substring_safety_wit_4 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (problem_7_pre_z rows )) ,
  ((( &( "hit" ) )) # Ptr  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 strings_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_substring_safety_wit_5 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (problem_7_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 strings_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_substring_safety_wit_6 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out <> 0)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH12 : (output_size = (Zlength (output_rows_i)))) (PreH13 : (output_size = (Zlength (output_ptrs)))) (PreH14 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "hit" ) )) # Ptr  |-> hit)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition filter_by_substring_safety_wit_7 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out <> 0)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH12 : (output_size = (Zlength (output_rows_i)))) (PreH13 : (output_size = (Zlength (output_ptrs)))) (PreH14 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) (PreH15 : (hit <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "hit" ) )) # Ptr  |-> hit)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition filter_by_substring_safety_wit_8 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out <> 0)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH12 : (output_size = (Zlength (output_rows_i)))) (PreH13 : (output_size = (Zlength (output_ptrs)))) (PreH14 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) (PreH15 : (hit <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "hit" ) )) # Ptr  |-> hit)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition filter_by_substring_safety_wit_9 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out <> 0)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH12 : (output_size = (Zlength (output_rows_i)))) (PreH13 : (output_size = (Zlength (output_ptrs)))) (PreH14 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) (PreH15 : (hit <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "hit" ) )) # Ptr  |-> hit)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition filter_by_substring_safety_wit_10 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (hit = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_7 rows strings_size_pre )) (PreH8 : (valid_string substring_l )) (PreH9 : ((string_length (substring_l)) < INT_MAX)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH13 : (output_size = (Zlength (output_rows_i)))) (PreH14 : (output_size = (Zlength (output_ptrs)))) (PreH15 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "hit" ) )) # Ptr  |-> hit)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition filter_by_substring_entail_wit_1 := 
(
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (problem_7_pre_z rows )) ,
  (PtrArray.undef_full retval_2 strings_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (output_ptrs: (@list Z))  (output_rows_i: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (filter_substring_state_7 rows substring_l 0 output_rows_i ) ” 
  &&  “ (0 = (Zlength (output_rows_i))) ” 
  &&  “ (0 = (Zlength (output_ptrs))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg retval_2 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_2 0 strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (problem_7_pre_z rows )) ,
  TT && emp 
|--
  EX (output_rows_i: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (filter_substring_state_7 rows substring_l 0 output_rows_i ) ” 
  &&  “ (0 = (Zlength (output_rows_i))) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition filter_by_substring_entail_wit_2 := 
(
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (data: Z) (output_ptrs_2: (@list Z)) (output_rows_i_2: (@list (@list Z))) (output_size: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_7 rows strings_size_pre )) (PreH8 : (valid_string substring_l )) (PreH9 : ((string_length (substring_l)) < INT_MAX)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH13 : (output_size = (Zlength (output_rows_i_2)))) (PreH14 : (output_size = (Zlength (output_ptrs_2)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (row_ptr: Z)  (output_ptrs: (@list Z))  (output_rows_i: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (filter_substring_state_7 rows substring_l i output_rows_i ) ” 
  &&  “ (output_size = (Zlength (output_rows_i))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_i_2: (@list (@list Z))) (output_size: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (out <> 0)) (PreH9 : (rows_well_formed_7 rows strings_size_pre )) (PreH10 : (valid_string substring_l )) (PreH11 : ((string_length (substring_l)) < INT_MAX)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH15 : (output_size = (Zlength (output_rows_i_2)))) (PreH16 : (output_size = (Zlength (output_ptrs_2)))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  EX (output_rows_i: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (filter_substring_state_7 rows substring_l i output_rows_i ) ” 
  &&  “ (output_size = (Zlength (output_rows_i))) ” 
  &&  “ (output_size = (Zlength (output_ptrs_2))) ”
  &&  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition filter_by_substring_entail_wit_3 := 
(
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (output_size: Z) (data: Z) (retval: Z) (PreH1 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l retval row_ptr )) (PreH2 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (out <> 0)) (PreH9 : (rows_well_formed_7 rows strings_size_pre )) (PreH10 : (valid_string substring_l )) (PreH11 : ((string_length (substring_l)) < INT_MAX)) (PreH12 : (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH17 : (output_size = (Zlength (output_rows_i_2)))) (PreH18 : (output_size = (Zlength (output_ptrs_2)))) ,
  (store_string row_ptr (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string substring_pre substring_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows_i: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (filter_substring_state_7 rows substring_l i output_rows_i ) ” 
  &&  “ (output_size = (Zlength (output_rows_i))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l retval row_ptr ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (output_size: Z) (retval: Z) (PreH1 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l retval row_ptr )) (PreH2 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (out <> 0)) (PreH9 : (rows_well_formed_7 rows strings_size_pre )) (PreH10 : (valid_string substring_l )) (PreH11 : ((string_length (substring_l)) < INT_MAX)) (PreH12 : (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH17 : (output_size = (Zlength (output_rows_i_2)))) (PreH18 : (output_size = (Zlength (output_ptrs_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  EX (output_rows_i: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (filter_substring_state_7 rows substring_l i output_rows_i ) ” 
  &&  “ (output_size = (Zlength (output_rows_i))) ” 
  &&  “ (output_size = (Zlength (output_ptrs_2))) ” 
  &&  “ (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l retval row_ptr ) ”
  &&  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition filter_by_substring_entail_wit_4 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (hit <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_7 rows strings_size_pre )) (PreH8 : (valid_string substring_l )) (PreH9 : ((string_length (substring_l)) < INT_MAX)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH13 : (output_size = (Zlength (output_rows_i_2)))) (PreH14 : (output_size = (Zlength (output_ptrs_2)))) (PreH15 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows_i: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (filter_substring_state_7 rows substring_l i output_rows_i ) ” 
  &&  “ (output_size = (Zlength (output_rows_i))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur ) ” 
  &&  “ (hit <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
.

Definition filter_by_substring_entail_wit_5_1 := 
(
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out <> 0)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= i)) (PreH11 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH12 : (output_size = (Zlength (output_rows_i_2)))) (PreH13 : (output_size = (Zlength (output_ptrs_2)))) (PreH14 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) (PreH15 : (hit <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows_i: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (filter_substring_state_7 rows substring_l (i + 1 ) output_rows_i ) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_rows_i))) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 (output_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (output_size + 1 ) strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out <> 0)) (PreH8 : (rows_well_formed_7 rows strings_size_pre )) (PreH9 : (valid_string substring_l )) (PreH10 : ((string_length (substring_l)) < INT_MAX)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH14 : (output_size = (Zlength (output_rows_i_2)))) (PreH15 : (output_size = (Zlength (output_ptrs_2)))) (PreH16 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) (PreH17 : (hit <> 0)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (((data + (output_size * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (output_ptrs: (@list Z))  (output_rows_i: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (filter_substring_state_7 rows substring_l (i + 1 ) output_rows_i ) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_rows_i))) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_ptrs))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (PtrArray.seg data 0 (output_size + 1 ) output_ptrs )
).

Definition filter_by_substring_entail_wit_5_2 := 
(
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (data: Z) (PreH1 : (hit = 0)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_7 rows strings_size_pre )) (PreH8 : (valid_string substring_l )) (PreH9 : ((string_length (substring_l)) < INT_MAX)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH13 : (output_size = (Zlength (output_rows_i_2)))) (PreH14 : (output_size = (Zlength (output_ptrs_2)))) (PreH15 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs_2 )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  EX (output_ptrs: (@list Z))  (output_rows_i: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (filter_substring_state_7 rows substring_l (i + 1 ) output_rows_i ) ” 
  &&  “ (output_size = (Zlength (output_rows_i))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (cur: Z) (hit: Z) (PreH1 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (hit = 0)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (out <> 0)) (PreH9 : (rows_well_formed_7 rows strings_size_pre )) (PreH10 : (valid_string substring_l )) (PreH11 : ((string_length (substring_l)) < INT_MAX)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (filter_substring_state_7 rows substring_l i output_rows_i_2 )) (PreH15 : (output_size = (Zlength (output_rows_i_2)))) (PreH16 : (output_size = (Zlength (output_ptrs_2)))) (PreH17 : (strstr_result (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) substring_l hit cur )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (output_rows_i: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (filter_substring_state_7 rows substring_l (i + 1 ) output_rows_i ) ” 
  &&  “ (output_size = (Zlength (output_rows_i))) ” 
  &&  “ (output_size = (Zlength (output_ptrs_2))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition filter_by_substring_return_wit_1 := 
(
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (data_2: Z) (output_ptrs_2: (@list Z)) (output_rows_i: (@list (@list Z))) (output_size_2: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_7 rows strings_size_pre )) (PreH8 : (valid_string substring_l )) (PreH9 : ((string_length (substring_l)) < INT_MAX)) (PreH10 : (0 <= output_size_2)) (PreH11 : (output_size_2 <= i)) (PreH12 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH13 : (output_size_2 = (Zlength (output_rows_i)))) (PreH14 : (output_size_2 = (Zlength (output_ptrs_2)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data_2 0 output_size_2 output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 output_size_2 strings_size_pre )
|--
  EX (data: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= strings_size_pre) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (problem_7_spec_z rows substring_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
) \/
(
forall (strings_size_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (data_2: Z) (output_ptrs_2: (@list Z)) (output_rows_i: (@list (@list Z))) (output_size_2: Z) (out: Z) (i: Z) (PreH1 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out <> 0)) (PreH8 : (rows_well_formed_7 rows strings_size_pre )) (PreH9 : (valid_string substring_l )) (PreH10 : ((string_length (substring_l)) < INT_MAX)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= i)) (PreH13 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH14 : (output_size_2 = (Zlength (output_rows_i)))) (PreH15 : (output_size_2 = (Zlength (output_ptrs_2)))) ,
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
  &&  “ (problem_7_spec_z rows substring_l output_rows ) ”
  &&  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) strings_size_pre )
).

Definition filter_by_substring_partial_solve_wit_1 := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_7 rows strings_size_pre )) (PreH4 : (valid_string substring_l )) (PreH5 : ((string_length (substring_l)) < INT_MAX)) (PreH6 : (problem_7_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (store_string substring_pre substring_l )
|--
  “ (0 <= ((string_length (substring_l)) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (problem_7_pre_z rows ) ”
  &&  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition filter_by_substring_partial_solve_wit_2_pure := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_7 rows strings_size_pre )) (PreH6 : (valid_string substring_l )) (PreH7 : ((string_length (substring_l)) < INT_MAX)) (PreH8 : (problem_7_pre_z rows )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ”
.

Definition filter_by_substring_partial_solve_wit_2_aux := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (substring_l)) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_7 rows strings_size_pre )) (PreH6 : (valid_string substring_l )) (PreH7 : ((string_length (substring_l)) < INT_MAX)) (PreH8 : (problem_7_pre_z rows )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (substring_l)) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (problem_7_pre_z rows ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full substring_pre ((string_length (substring_l)) + 1 ) (c_string (substring_l)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition filter_by_substring_partial_solve_wit_2 := filter_by_substring_partial_solve_wit_2_pure -> filter_by_substring_partial_solve_wit_2_aux.

Definition filter_by_substring_partial_solve_wit_3_pure := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i: (@list (@list Z))) (output_ptrs: (@list Z)) (hit0: Z) (row_ptr: Z) (i: Z) (out: Z) (output_size: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out <> 0)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH14 : (output_size = (Zlength (output_rows_i)))) (PreH15 : (output_size = (Zlength (output_ptrs)))) ,
  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "hit" ) )) # Ptr  |-> hit0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ”
.

Definition filter_by_substring_partial_solve_wit_3_aux := 
forall (substring_pre: Z) (strings_size_pre: Z) (strings_pre: Z) (substring_l: (@list Z)) (rows: (@list (@list Z))) (output_rows_i: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (output_size: Z) (data: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out <> 0)) (PreH6 : (rows_well_formed_7 rows strings_size_pre )) (PreH7 : (valid_string substring_l )) (PreH8 : ((string_length (substring_l)) < INT_MAX)) (PreH9 : (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= i)) (PreH13 : (filter_substring_state_7 rows substring_l i output_rows_i )) (PreH14 : (output_size = (Zlength (output_rows_i)))) (PreH15 : (output_size = (Zlength (output_ptrs)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string substring_pre substring_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
|--
  “ (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (substring_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_7 rows strings_size_pre ) ” 
  &&  “ (valid_string substring_l ) ” 
  &&  “ ((string_length (substring_l)) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (filter_substring_state_7 rows substring_l i output_rows_i ) ” 
  &&  “ (output_size = (Zlength (output_rows_i))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ”
  &&  (store_string row_ptr (row_payload_z_7 ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string substring_pre substring_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size strings_size_pre )
.

Definition filter_by_substring_partial_solve_wit_3 := filter_by_substring_partial_solve_wit_3_pure -> filter_by_substring_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_filter_by_substring_safety_wit_1 : filter_by_substring_safety_wit_1.
Axiom proof_of_filter_by_substring_safety_wit_2 : filter_by_substring_safety_wit_2.
Axiom proof_of_filter_by_substring_safety_wit_3 : filter_by_substring_safety_wit_3.
Axiom proof_of_filter_by_substring_safety_wit_4 : filter_by_substring_safety_wit_4.
Axiom proof_of_filter_by_substring_safety_wit_5 : filter_by_substring_safety_wit_5.
Axiom proof_of_filter_by_substring_safety_wit_6 : filter_by_substring_safety_wit_6.
Axiom proof_of_filter_by_substring_safety_wit_7 : filter_by_substring_safety_wit_7.
Axiom proof_of_filter_by_substring_safety_wit_8 : filter_by_substring_safety_wit_8.
Axiom proof_of_filter_by_substring_safety_wit_9 : filter_by_substring_safety_wit_9.
Axiom proof_of_filter_by_substring_safety_wit_10 : filter_by_substring_safety_wit_10.
Axiom proof_of_filter_by_substring_entail_wit_1 : filter_by_substring_entail_wit_1.
Axiom proof_of_filter_by_substring_entail_wit_2 : filter_by_substring_entail_wit_2.
Axiom proof_of_filter_by_substring_entail_wit_3 : filter_by_substring_entail_wit_3.
Axiom proof_of_filter_by_substring_entail_wit_4 : filter_by_substring_entail_wit_4.
Axiom proof_of_filter_by_substring_entail_wit_5_1 : filter_by_substring_entail_wit_5_1.
Axiom proof_of_filter_by_substring_entail_wit_5_2 : filter_by_substring_entail_wit_5_2.
Axiom proof_of_filter_by_substring_return_wit_1 : filter_by_substring_return_wit_1.
Axiom proof_of_filter_by_substring_partial_solve_wit_1 : filter_by_substring_partial_solve_wit_1.
Axiom proof_of_filter_by_substring_partial_solve_wit_2_pure : filter_by_substring_partial_solve_wit_2_pure.
Axiom proof_of_filter_by_substring_partial_solve_wit_2 : filter_by_substring_partial_solve_wit_2.
Axiom proof_of_filter_by_substring_partial_solve_wit_3_pure : filter_by_substring_partial_solve_wit_3_pure.
Axiom proof_of_filter_by_substring_partial_solve_wit_3 : filter_by_substring_partial_solve_wit_3.

End VC_Correct.
