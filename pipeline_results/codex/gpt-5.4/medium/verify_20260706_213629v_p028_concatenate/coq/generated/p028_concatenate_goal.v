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
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
Require Import p028_concatenate.

(*----- Function p028_concatenate -----*)

Definition p028_concatenate_safety_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : ((Zlength (rows)) = strings_size_pre)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < strings_size_pre)) -> (valid_cstring_bytes (Znth (k) (rows) ((@nil Z))) ))) (PreH5 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p028_concatenate_safety_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : ((Zlength (rows)) = strings_size_pre)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < strings_size_pre)) -> (valid_cstring_bytes (Znth (k) (rows) ((@nil Z))) ))) (PreH5 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 1)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p028_concatenate_safety_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : ((Zlength (rows)) = strings_size_pre)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < strings_size_pre)) -> (valid_cstring_bytes (Znth (k) (rows) ((@nil Z))) ))) (PreH5 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 1)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p028_concatenate_safety_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + retval )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + retval )) ”
).

Definition p028_concatenate_safety_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ”
.

Definition p028_concatenate_safety_wit_4_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (total + retval )) ”
.

Definition p028_concatenate_safety_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> (total + retval ))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p028_concatenate_safety_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p028_concatenate_safety_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ False ”
.

Definition p028_concatenate_safety_wit_8 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p028_concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (0 <= k)) (PreH7 : ((k + len ) < total)) (PreH8 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = strings_size_pre)) (PreH12 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH13 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + len ) (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition p028_concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (len: Z) (dst: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : ((dst + (len * sizeof(CHAR) ) ) = (out + (k * sizeof(CHAR) ) ))) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH12 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p028_concatenate_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (k = (Zlength ((concat_cstring_rows (rows)))))) (PreH2 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre < INT_MAX)) (PreH5 : ((Zlength (rows)) = strings_size_pre)) (PreH6 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH7 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (concat_cstring_rows (rows)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p028_concatenate_entail_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : ((Zlength (rows)) = strings_size_pre)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < strings_size_pre)) -> (valid_cstring_bytes (Znth (k) (rows) ((@nil Z))) ))) (PreH5 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (1 = ((Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre < INT_MAX)) (PreH5 : ((Zlength (rows)) = strings_size_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < strings_size_pre)) -> (valid_cstring_bytes (Znth (k) (rows) ((@nil Z))) ))) (PreH7 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "k" ) )) # Int  |-> 0)
|--
  “ (1 = ((Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))) + 1 )) ”
  &&  emp
).

Definition p028_concatenate_entail_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre < INT_MAX)) (PreH5 : ((Zlength (rows)) = strings_size_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < strings_size_pre)) -> (valid_cstring_bytes (Znth (k) (rows) ((@nil Z))) ))) (PreH7 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "k" ) )) # Int  |-> 0)
|--
  “ (1 = ((Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))) + 1 )) ”
.

Definition p028_concatenate_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition p028_concatenate_entail_wit_2_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ”
.

Definition p028_concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition p028_concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre < INT_MAX)) (PreH6 : ((Zlength (rows)) = strings_size_pre)) (PreH7 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH8 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
).

Definition p028_concatenate_entail_wit_3_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition p028_concatenate_entail_wit_3_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition p028_concatenate_entail_wit_3_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition p028_concatenate_entail_wit_3_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
.

Definition p028_concatenate_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
.

Definition p028_concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ ((total + retval ) = ((Zlength ((concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) = ((Zlength ((concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))))) + 1 )) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition p028_concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) = ((Zlength ((concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))))) + 1 )) ”
.

Definition p028_concatenate_entail_wit_4_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH11 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition p028_concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (k: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) (0) (rows))))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full retval k (concat_cstring_rows ((sublist (0) (0) (rows)))) )
  **  (CharArray.undef_seg retval k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ”
  &&  ((( &( "k" ) )) # Int  |-> (Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))))
  **  (CharArray.full retval (Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))) (concat_cstring_rows ((sublist (0) (0) (rows)))) )
  **  (CharArray.undef_seg retval (Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))) total )
).

Definition p028_concatenate_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ”
.

Definition p028_concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  ((( &( "k" ) )) # Int  |-> (Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))))
  **  (CharArray.full retval (Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))) (concat_cstring_rows ((sublist (0) (0) (rows)))) )
  **  (CharArray.undef_seg retval (Zlength ((concat_cstring_rows ((sublist (0) (0) (rows)))))) total )
.

Definition p028_concatenate_entail_wit_6 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows))))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH6 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition p028_concatenate_entail_wit_6_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH6 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ”
.

Definition p028_concatenate_entail_wit_6_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH6 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre < INT_MAX)) (PreH9 : ((Zlength (rows)) = strings_size_pre)) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition p028_concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH4 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows))))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
).

Definition p028_concatenate_entail_wit_7_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition p028_concatenate_entail_wit_7_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition p028_concatenate_entail_wit_7_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition p028_concatenate_entail_wit_7_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
.

Definition p028_concatenate_entail_wit_7_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH10 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH11 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
.

Definition p028_concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= k)) (PreH3 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH13 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH17 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ ((out + (k * sizeof(CHAR) ) ) = (out + k )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows))))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= k)) (PreH3 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH13 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH17 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) < total) ” 
  &&  “ (0 <= retval) ”
  &&  (CharArray.full row_ptr retval (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
).

Definition p028_concatenate_entail_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= k)) (PreH3 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH13 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH17 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) < total) ”
.

Definition p028_concatenate_entail_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= k)) (PreH3 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH13 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH17 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= retval) ”
.

Definition p028_concatenate_entail_wit_8_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= k)) (PreH3 : (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH13 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH17 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out k total )
|--
  (CharArray.full row_ptr retval (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
.

Definition p028_concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (dst: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = dst)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (0 <= k)) (PreH9 : ((k + len ) < total)) (PreH10 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH11 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH12 : (0 <= strings_size_pre)) (PreH13 : (strings_size_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = strings_size_pre)) (PreH15 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH16 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH17 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH20 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full dst len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (dst: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = dst)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (0 <= k)) (PreH9 : ((k + len ) < total)) (PreH10 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH11 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH12 : (0 <= strings_size_pre)) (PreH13 : (strings_size_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = strings_size_pre)) (PreH15 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH16 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH17 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH20 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full dst len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
).

Definition p028_concatenate_entail_wit_9_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (dst: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = dst)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (0 <= k)) (PreH9 : ((k + len ) < total)) (PreH10 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH11 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH12 : (0 <= strings_size_pre)) (PreH13 : (strings_size_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = strings_size_pre)) (PreH15 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH16 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH17 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH20 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full dst len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
.

Definition p028_concatenate_entail_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (0 <= k)) (PreH7 : ((k + len ) < total)) (PreH8 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = strings_size_pre)) (PreH12 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH13 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  EX (dst: Z)  (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((dst + (len * sizeof(CHAR) ) ) = (out + ((k + len ) * sizeof(CHAR) ) )) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (0 <= k)) (PreH7 : ((k + len ) < total)) (PreH8 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = strings_size_pre)) (PreH12 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH13 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  TT && emp 
|--
  EX (dst: Z)  (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((dst + (len * sizeof(CHAR) ) ) = (out + ((k + len ) * sizeof(CHAR) ) )) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
).

Definition p028_concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (len: Z) (dst: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : ((dst + (len * sizeof(CHAR) ) ) = (out + (k * sizeof(CHAR) ) ))) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH12 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) ((i + 1 )) (rows))))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) ((i + 1 )) (rows)))) )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (len: Z) (dst: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : ((dst + (len * sizeof(CHAR) ) ) = (out + (k * sizeof(CHAR) ) ))) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH12 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  TT && emp 
|--
  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) ((i + 1 )) (rows))))))) ”
  &&  emp
).

Definition p028_concatenate_entail_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (len: Z) (dst: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : ((dst + (len * sizeof(CHAR) ) ) = (out + (k * sizeof(CHAR) ) ))) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre < INT_MAX)) (PreH10 : ((Zlength (rows)) = strings_size_pre)) (PreH11 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH12 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  TT && emp 
|--
  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) ((i + 1 )) (rows))))))) ”
.

Definition p028_concatenate_entail_wit_12 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (k = (Zlength ((concat_cstring_rows (rows))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_cstring_rows (rows)) )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  TT && emp 
|--
  “ (k = (Zlength ((concat_cstring_rows (rows))))) ” 
  &&  “ ((concat_cstring_rows ((sublist (0) (i) (rows)))) = (concat_cstring_rows (rows))) ”
  &&  emp
).

Definition p028_concatenate_entail_wit_12_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  TT && emp 
|--
  “ (k = (Zlength ((concat_cstring_rows (rows))))) ”
.

Definition p028_concatenate_entail_wit_12_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH5 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre < INT_MAX)) (PreH8 : ((Zlength (rows)) = strings_size_pre)) (PreH9 : forall (k0_2: Z) , (((0 <= k0_2) /\ (k0_2 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0_2) (rows) ((@nil Z))) ))) (PreH10 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  TT && emp 
|--
  “ ((concat_cstring_rows ((sublist (0) (i) (rows)))) = (concat_cstring_rows (rows))) ”
.

Definition p028_concatenate_return_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (k = (Zlength ((concat_cstring_rows (rows)))))) (PreH3 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre < INT_MAX)) (PreH6 : ((Zlength (rows)) = strings_size_pre)) (PreH7 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH8 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full out (k + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (out <> 0) ” 
  &&  “ (all_ascii (concat_cstring_rows (rows)) ) ” 
  &&  “ (no_zero (concat_cstring_rows (rows)) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength ((concat_cstring_rows (rows)))) + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (k = (Zlength ((concat_cstring_rows (rows)))))) (PreH4 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full out (k + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
|--
  “ (no_zero (concat_cstring_rows (rows)) ) ” 
  &&  “ (all_ascii (concat_cstring_rows (rows)) ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((Zlength ((concat_cstring_rows (rows)))) + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
).

Definition p028_concatenate_return_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (k = (Zlength ((concat_cstring_rows (rows)))))) (PreH4 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full out (k + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
|--
  “ (no_zero (concat_cstring_rows (rows)) ) ”
.

Definition p028_concatenate_return_wit_1_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (k = (Zlength ((concat_cstring_rows (rows)))))) (PreH4 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full out (k + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
|--
  “ (all_ascii (concat_cstring_rows (rows)) ) ”
.

Definition p028_concatenate_return_wit_1_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (k = (Zlength ((concat_cstring_rows (rows)))))) (PreH4 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full out (k + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
|--
  “ (out <> 0) ”
.

Definition p028_concatenate_return_wit_1_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (k = (Zlength ((concat_cstring_rows (rows)))))) (PreH4 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharArray.full out (k + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
|--
  (CharArray.full out ((Zlength ((concat_cstring_rows (rows)))) + 1 ) (app ((concat_cstring_rows (rows))) ((cons (0) ((@nil Z))))) )
.

Definition p028_concatenate_partial_solve_wit_1_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre < INT_MAX)) (PreH6 : ((Zlength (rows)) = strings_size_pre)) (PreH7 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH9 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH13 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition p028_concatenate_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre < INT_MAX)) (PreH6 : ((Zlength (rows)) = strings_size_pre)) (PreH7 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH9 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH13 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition p028_concatenate_partial_solve_wit_1 := p028_concatenate_partial_solve_wit_1_pure -> p028_concatenate_partial_solve_wit_1_aux.

Definition p028_concatenate_partial_solve_wit_2_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (0 < total) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (strings_size_pre >= INT_MIN)) (PreH5 : (total >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (i >= strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = strings_size_pre)) (PreH14 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ”
).

Definition p028_concatenate_partial_solve_wit_2_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (strings_size_pre >= INT_MIN)) (PreH5 : (total >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (i >= strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = strings_size_pre)) (PreH14 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 < total) ”
.

Definition p028_concatenate_partial_solve_wit_2_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (strings_size_pre >= INT_MIN)) (PreH5 : (total >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (i >= strings_size_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = strings_size_pre)) (PreH14 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH15 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ”
.

Definition p028_concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH9 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (0 < total) ” 
  &&  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition p028_concatenate_partial_solve_wit_2 := p028_concatenate_partial_solve_wit_2_pure -> p028_concatenate_partial_solve_wit_2_aux.

Definition p028_concatenate_partial_solve_wit_3_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH4 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH10 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH14 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition p028_concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH4 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre < INT_MAX)) (PreH7 : ((Zlength (rows)) = strings_size_pre)) (PreH8 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH10 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH14 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows))))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharArray.full row_ptr ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out k total )
.

Definition p028_concatenate_partial_solve_wit_3 := p028_concatenate_partial_solve_wit_3_pure -> p028_concatenate_partial_solve_wit_3_aux.

Definition p028_concatenate_partial_solve_wit_4_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (dst: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (dst = (out + k ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (0 <= k)) (PreH8 : ((k + len ) < total)) (PreH9 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH10 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = strings_size_pre)) (PreH14 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH16 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH19 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_full dst len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition p028_concatenate_partial_solve_wit_4_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (dst: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (dst = (out + k ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (0 <= k)) (PreH8 : ((k + len ) < total)) (PreH9 : (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows)))))))) (PreH10 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = strings_size_pre)) (PreH14 : (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) )) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH16 : (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH19 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_full dst len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (dst = (out + k )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (len = (Zlength ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (k = (Zlength ((concat_cstring_rows ((sublist (0) (i) (rows))))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ (valid_cstring_bytes (Znth (i) (rows) ((@nil Z))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((cstring_payload ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (all_ascii (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (no_zero (cstring_payload ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (CharArray.undef_full dst len )
  **  (CharArray.full row_ptr len (cstring_payload ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k (concat_cstring_rows ((sublist (0) (i) (rows)))) )
  **  (CharArray.undef_seg out (k + len ) total )
.

Definition p028_concatenate_partial_solve_wit_4 := p028_concatenate_partial_solve_wit_4_pure -> p028_concatenate_partial_solve_wit_4_aux.

Definition p028_concatenate_partial_solve_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (k = (Zlength ((concat_cstring_rows (rows)))))) (PreH2 : (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre < INT_MAX)) (PreH5 : ((Zlength (rows)) = strings_size_pre)) (PreH6 : forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) ))) (PreH7 : (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_cstring_rows (rows)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= k) ” 
  &&  “ (k = (Zlength ((concat_cstring_rows (rows))))) ” 
  &&  “ (total = ((Zlength ((concat_cstring_rows (rows)))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = strings_size_pre) ” 
  &&  “ forall (k0: Z) , (((0 <= k0) /\ (k0 < strings_size_pre)) -> (valid_cstring_bytes (Znth (k0) (rows) ((@nil Z))) )) ” 
  &&  “ (((Zlength ((concat_cstring_rows (rows)))) + 1 ) < INT_MAX) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_cstring_rows (rows)) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.
Include ptr_array2_Strategy_Correct.

Axiom proof_of_p028_concatenate_safety_wit_1 : p028_concatenate_safety_wit_1.
Axiom proof_of_p028_concatenate_safety_wit_2 : p028_concatenate_safety_wit_2.
Axiom proof_of_p028_concatenate_safety_wit_3 : p028_concatenate_safety_wit_3.
Axiom proof_of_p028_concatenate_safety_wit_4 : p028_concatenate_safety_wit_4.
Axiom proof_of_p028_concatenate_safety_wit_5 : p028_concatenate_safety_wit_5.
Axiom proof_of_p028_concatenate_safety_wit_6 : p028_concatenate_safety_wit_6.
Axiom proof_of_p028_concatenate_safety_wit_7 : p028_concatenate_safety_wit_7.
Axiom proof_of_p028_concatenate_safety_wit_8 : p028_concatenate_safety_wit_8.
Axiom proof_of_p028_concatenate_safety_wit_9 : p028_concatenate_safety_wit_9.
Axiom proof_of_p028_concatenate_safety_wit_10 : p028_concatenate_safety_wit_10.
Axiom proof_of_p028_concatenate_safety_wit_11 : p028_concatenate_safety_wit_11.
Axiom proof_of_p028_concatenate_entail_wit_1 : p028_concatenate_entail_wit_1.
Axiom proof_of_p028_concatenate_entail_wit_2 : p028_concatenate_entail_wit_2.
Axiom proof_of_p028_concatenate_entail_wit_3 : p028_concatenate_entail_wit_3.
Axiom proof_of_p028_concatenate_entail_wit_4 : p028_concatenate_entail_wit_4.
Axiom proof_of_p028_concatenate_entail_wit_5 : p028_concatenate_entail_wit_5.
Axiom proof_of_p028_concatenate_entail_wit_6 : p028_concatenate_entail_wit_6.
Axiom proof_of_p028_concatenate_entail_wit_7 : p028_concatenate_entail_wit_7.
Axiom proof_of_p028_concatenate_entail_wit_8 : p028_concatenate_entail_wit_8.
Axiom proof_of_p028_concatenate_entail_wit_9 : p028_concatenate_entail_wit_9.
Axiom proof_of_p028_concatenate_entail_wit_10 : p028_concatenate_entail_wit_10.
Axiom proof_of_p028_concatenate_entail_wit_11 : p028_concatenate_entail_wit_11.
Axiom proof_of_p028_concatenate_entail_wit_12 : p028_concatenate_entail_wit_12.
Axiom proof_of_p028_concatenate_return_wit_1 : p028_concatenate_return_wit_1.
Axiom proof_of_p028_concatenate_partial_solve_wit_1_pure : p028_concatenate_partial_solve_wit_1_pure.
Axiom proof_of_p028_concatenate_partial_solve_wit_1 : p028_concatenate_partial_solve_wit_1.
Axiom proof_of_p028_concatenate_partial_solve_wit_2_pure : p028_concatenate_partial_solve_wit_2_pure.
Axiom proof_of_p028_concatenate_partial_solve_wit_2 : p028_concatenate_partial_solve_wit_2.
Axiom proof_of_p028_concatenate_partial_solve_wit_3_pure : p028_concatenate_partial_solve_wit_3_pure.
Axiom proof_of_p028_concatenate_partial_solve_wit_3 : p028_concatenate_partial_solve_wit_3.
Axiom proof_of_p028_concatenate_partial_solve_wit_4_pure : p028_concatenate_partial_solve_wit_4_pure.
Axiom proof_of_p028_concatenate_partial_solve_wit_4 : p028_concatenate_partial_solve_wit_4.
Axiom proof_of_p028_concatenate_partial_solve_wit_5 : p028_concatenate_partial_solve_wit_5.

End VC_Correct.
