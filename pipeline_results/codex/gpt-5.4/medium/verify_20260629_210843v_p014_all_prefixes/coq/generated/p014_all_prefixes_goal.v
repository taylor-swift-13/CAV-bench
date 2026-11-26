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
Require Import string_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.

(*----- Function p014_all_prefixes -----*)

Definition p014_all_prefixes_safety_wit_1 := 
forall (out_size_pre: Z) (str_pre: Z) (str0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str0)))) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_2 retval )
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (store_string str_pre str0 )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((out_size_pre) # Int  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p014_all_prefixes_safety_wit_2 := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH3 : (n = (string_length (str0)))) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ ((i + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition p014_all_prefixes_safety_wit_3 := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH3 : (n = (string_length (str0)))) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p014_all_prefixes_safety_wit_4 := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH3 : (n = (string_length (str0)))) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH8 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (CharArray.undef_full row_ptr (i + 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p014_all_prefixes_safety_wit_5 := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH3 : (n = (string_length (str0)))) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH8 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (CharArray.undef_full row_ptr (i + 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p014_all_prefixes_safety_wit_6 := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval = row_ptr)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH9 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.full row_ptr (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p014_all_prefixes_safety_wit_7 := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval = row_ptr)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH9 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.full row_ptr (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p014_all_prefixes_safety_wit_8 := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval = row_ptr)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH9 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.full row_ptr (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p014_all_prefixes_safety_wit_9 := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval = row_ptr)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH9 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.full row_ptr (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p014_all_prefixes_entail_wit_1 := 
(
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str0)))) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  (PtrArray.undef_full retval_2 retval )
  **  (store_string str_pre str0 )
  **  ((out_size_pre) # Int  |-> retval)
|--
  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ” 
  &&  “ (retval = (string_length (str0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((Zlength (rows)) = retval) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  (CharPtrArray2.full retval_2 0 (sublist (0) (0) (rows)) )
  **  (PtrArray.undef_full (retval_2 + (0 * sizeof(PTR) ) ) (retval - 0 ) )
  **  ((out_size_pre) # Int  |-> retval)
  **  (store_string str_pre str0 )
) \/
(
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str0)))) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  (PtrArray.undef_full retval_2 retval )
  **  (store_string str_pre str0 )
|--
  “ ((Zlength (rows)) = retval) ” 
  &&  “ (0 <= retval) ”
  &&  (CharPtrArray2.full retval_2 0 (sublist (0) (0) (rows)) )
  **  (PtrArray.undef_full (retval_2 + (0 * sizeof(PTR) ) ) (retval - 0 ) )
  **  (store_string str_pre str0 )
).

Definition p014_all_prefixes_entail_wit_1_split_goal_1 := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str0)))) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  (PtrArray.undef_full retval_2 retval )
  **  (store_string str_pre str0 )
|--
  “ ((Zlength (rows)) = retval) ”
.

Definition p014_all_prefixes_entail_wit_1_split_goal_2 := 
forall (str_pre: Z) (str0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str0)))) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  (PtrArray.undef_full retval_2 retval )
  **  (store_string str_pre str0 )
|--
  “ (0 <= retval) ”
.

Definition p014_all_prefixes_entail_wit_1_split_goal_spatial := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str0)))) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  (PtrArray.undef_full retval_2 retval )
  **  (store_string str_pre str0 )
|--
  (CharPtrArray2.full retval_2 0 (sublist (0) (0) (rows)) )
  **  (PtrArray.undef_full (retval_2 + (0 * sizeof(PTR) ) ) (retval - 0 ) )
  **  (store_string str_pre str0 )
.

Definition p014_all_prefixes_entail_wit_2 := 
(
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (data: Z) (i: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (PtrArray.undef_full (data + (i * sizeof(PTR) ) ) (n - i ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str0))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
) \/
(
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (data: Z) (i: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (PtrArray.undef_full (data + (i * sizeof(PTR) ) ) (n - i ) )
  **  (store_string str_pre str0 )
|--
  EX (x: Z) ,
  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str0))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> x)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (store_string str_pre str0 )
).

Definition p014_all_prefixes_entail_wit_3 := 
(
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  EX (row_ptr: Z) ,
  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str0))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ (all_ascii (sublist (0) ((i + 1 )) (str0)) ) ” 
  &&  “ ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 )) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (CharArray.undef_full row_ptr (i + 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
) \/
(
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.undef_missing_i retval (i + 1 ) 0 (i + 2 ) )
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (store_string str_pre str0 )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 )) ” 
  &&  “ (all_ascii (sublist (0) ((i + 1 )) (str0)) ) ”
  &&  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (store_string str_pre str0 )
).

Definition p014_all_prefixes_entail_wit_3_split_goal_1 := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.undef_missing_i retval (i + 1 ) 0 (i + 2 ) )
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (store_string str_pre str0 )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z)))))) ”
.

Definition p014_all_prefixes_entail_wit_3_split_goal_2 := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.undef_missing_i retval (i + 1 ) 0 (i + 2 ) )
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (store_string str_pre str0 )
|--
  “ ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 )) ”
.

Definition p014_all_prefixes_entail_wit_3_split_goal_3 := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.undef_missing_i retval (i + 1 ) 0 (i + 2 ) )
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (store_string str_pre str0 )
|--
  “ (all_ascii (sublist (0) ((i + 1 )) (str0)) ) ”
.

Definition p014_all_prefixes_entail_wit_3_split_goal_spatial := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.undef_missing_i retval (i + 1 ) 0 (i + 2 ) )
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (store_string str_pre str0 )
|--
  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (store_string str_pre str0 )
.

Definition p014_all_prefixes_entail_wit_4 := 
(
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (retval = row_ptr)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH9 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.full row_ptr (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str0))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  (CharPtrArray2.full data (i + 1 ) (sublist (0) ((i + 1 )) (rows)) )
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) (n - (i + 1 ) ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
) \/
(
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (retval = row_ptr)) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH5 : (n = (string_length (str0)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH10 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.full row_ptr (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (store_string str_pre str0 )
|--
  “ (((Znth (0) (rows) ((@nil Z))) = (app ((sublist (0) ((0 + 1 )) (str0))) ((cons (0) ((@nil Z)))))) /\ ((Znth (((i + 1 ) - 1 )) (rows) ((@nil Z))) = (app ((sublist (0) ((((i + 1 ) - 1 ) + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  (CharPtrArray2.full data (i + 1 ) (sublist (0) ((i + 1 )) (rows)) )
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) (n - (i + 1 ) ) )
  **  (store_string str_pre str0 )
).

Definition p014_all_prefixes_entail_wit_4_split_goal_1 := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (retval = row_ptr)) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH5 : (n = (string_length (str0)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH10 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.full row_ptr (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (store_string str_pre str0 )
|--
  “ (((Znth (0) (rows) ((@nil Z))) = (app ((sublist (0) ((0 + 1 )) (str0))) ((cons (0) ((@nil Z)))))) /\ ((Znth (((i + 1 ) - 1 )) (rows) ((@nil Z))) = (app ((sublist (0) ((((i + 1 ) - 1 ) + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
.

Definition p014_all_prefixes_entail_wit_4_split_goal_spatial := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (retval: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (retval = row_ptr)) (PreH3 : (valid_string str0 )) (PreH4 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH5 : (n = (string_length (str0)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH10 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (rows) ((@nil Z))) = (app ((sublist (0) ((k_2 + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharArray.full row_ptr (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (store_string str_pre str0 )
|--
  (CharPtrArray2.full data (i + 1 ) (sublist (0) ((i + 1 )) (rows)) )
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) (n - (i + 1 ) ) )
  **  (store_string str_pre str0 )
.

Definition p014_all_prefixes_return_wit_1 := 
(
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (data: Z) (i_2: Z) (n: Z) (PreH1 : (i_2 >= n)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_2)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharPtrArray2.full data i_2 (sublist (0) (i_2) (rows)) )
  **  (PtrArray.undef_full (data + (i_2 * sizeof(PTR) ) ) (n - i_2 ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = (string_length (str0))) ” 
  &&  “ forall (i: Z) , (((0 <= i) /\ (i < (string_length (str0)))) -> ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  ((out_size_pre) # Int  |-> (string_length (str0)))
  **  (CharPtrArray2.full data (string_length (str0)) rows )
  **  (store_string str_pre str0 )
) \/
(
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (data: Z) (i_2: Z) (n: Z) (PreH1 : (i_2 >= n)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_2)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharPtrArray2.full data i_2 (sublist (0) (i_2) (rows)) )
  **  (PtrArray.undef_full (data + (i_2 * sizeof(PTR) ) ) (n - i_2 ) )
  **  (store_string str_pre str0 )
|--
  “ (((Znth (0) (rows) ((@nil Z))) = (app ((sublist (0) ((0 + 1 )) (str0))) ((cons (0) ((@nil Z)))))) /\ ((Znth (((string_length (str0)) - 1 )) (rows) ((@nil Z))) = (app ((sublist (0) ((((string_length (str0)) - 1 ) + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ” 
  &&  “ (data <> 0) ”
  &&  (CharPtrArray2.full data (string_length (str0)) rows )
  **  (store_string str_pre str0 )
).

Definition p014_all_prefixes_return_wit_1_split_goal_1 := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (data: Z) (i_2: Z) (n: Z) (PreH1 : (i_2 >= n)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_2)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharPtrArray2.full data i_2 (sublist (0) (i_2) (rows)) )
  **  (PtrArray.undef_full (data + (i_2 * sizeof(PTR) ) ) (n - i_2 ) )
  **  (store_string str_pre str0 )
|--
  “ (((Znth (0) (rows) ((@nil Z))) = (app ((sublist (0) ((0 + 1 )) (str0))) ((cons (0) ((@nil Z)))))) /\ ((Znth (((string_length (str0)) - 1 )) (rows) ((@nil Z))) = (app ((sublist (0) ((((string_length (str0)) - 1 ) + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
.

Definition p014_all_prefixes_return_wit_1_split_goal_2 := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (data: Z) (i_2: Z) (n: Z) (PreH1 : (i_2 >= n)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_2)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharPtrArray2.full data i_2 (sublist (0) (i_2) (rows)) )
  **  (PtrArray.undef_full (data + (i_2 * sizeof(PTR) ) ) (n - i_2 ) )
  **  (store_string str_pre str0 )
|--
  “ (data <> 0) ”
.

Definition p014_all_prefixes_return_wit_1_split_goal_spatial := 
forall (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (data: Z) (i_2: Z) (n: Z) (PreH1 : (i_2 >= n)) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH4 : (n = (string_length (str0)))) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_2)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharPtrArray2.full data i_2 (sublist (0) (i_2) (rows)) )
  **  (PtrArray.undef_full (data + (i_2 * sizeof(PTR) ) ) (n - i_2 ) )
  **  (store_string str_pre str0 )
|--
  (CharPtrArray2.full data (string_length (str0)) rows )
  **  (store_string str_pre str0 )
.

Definition p014_all_prefixes_partial_solve_wit_1_pure := 
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (str0: (@list Z)) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str0 )
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (valid_string str0 ) ” 
  &&  “ ((string_length (str0)) < INT_MAX) ”
.

Definition p014_all_prefixes_partial_solve_wit_1_aux := 
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (str0: (@list Z)) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  (store_string str_pre str0 )
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (valid_string str0 ) ” 
  &&  “ ((string_length (str0)) < INT_MAX) ” 
  &&  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ”
  &&  (store_string str_pre str0 )
  **  ((out_size_pre) # Int  |-> old_size)
.

Definition p014_all_prefixes_partial_solve_wit_1 := p014_all_prefixes_partial_solve_wit_1_pure -> p014_all_prefixes_partial_solve_wit_1_aux.

Definition p014_all_prefixes_partial_solve_wit_2_pure := 
(
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (str0: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str0)))) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  ((( &( "data" ) )) # Ptr  |->_)
  **  (store_string str_pre str0 )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ”
) \/
(
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (str0: (@list Z)) (retval: Z) (PreH1 : (old_size <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old_size >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (string_length (str0)))) (PreH6 : (valid_string str0 )) (PreH7 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  ((( &( "data" ) )) # Ptr  |->_)
  **  (store_string str_pre str0 )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (0 <= retval) ”
).

Definition p014_all_prefixes_partial_solve_wit_2_pure_split_goal_1 := 
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (str0: (@list Z)) (retval: Z) (PreH1 : (old_size <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old_size >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (string_length (str0)))) (PreH6 : (valid_string str0 )) (PreH7 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  ((( &( "data" ) )) # Ptr  |->_)
  **  (store_string str_pre str0 )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (0 <= retval) ”
.

Definition p014_all_prefixes_partial_solve_wit_2_aux := 
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (str0: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str0)))) (PreH2 : (valid_string str0 )) (PreH3 : (((string_length (str0)) + 1 ) < INT_MAX)) ,
  (store_string str_pre str0 )
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str0))) ” 
  &&  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ”
  &&  (store_string str_pre str0 )
  **  ((out_size_pre) # Int  |-> old_size)
.

Definition p014_all_prefixes_partial_solve_wit_2 := p014_all_prefixes_partial_solve_wit_2_pure -> p014_all_prefixes_partial_solve_wit_2_aux.

Definition p014_all_prefixes_partial_solve_wit_3_pure := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH3 : (n = (string_length (str0)))) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (0 < (i + 2 )) ” 
  &&  “ ((i + 2 ) < INT_MAX) ”
.

Definition p014_all_prefixes_partial_solve_wit_3_aux := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (n: Z) (i: Z) (data: Z) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH3 : (n = (string_length (str0)))) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (0 < (i + 2 )) ” 
  &&  “ ((i + 2 ) < INT_MAX) ” 
  &&  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str0))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
.

Definition p014_all_prefixes_partial_solve_wit_3 := p014_all_prefixes_partial_solve_wit_3_pure -> p014_all_prefixes_partial_solve_wit_3_aux.

Definition p014_all_prefixes_partial_solve_wit_4_pure := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH3 : (n = (string_length (str0)))) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH8 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (CharArray.undef_full row_ptr (i + 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (all_ascii (sublist (0) ((i + 1 )) (str0)) ) ” 
  &&  “ ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ”
.

Definition p014_all_prefixes_partial_solve_wit_4_aux := 
forall (out_size_pre: Z) (str_pre: Z) (rows: (@list (@list Z))) (str0: (@list Z)) (row_ptr: Z) (n: Z) (i: Z) (data: Z) (PreH1 : (valid_string str0 )) (PreH2 : (((string_length (str0)) + 1 ) < INT_MAX)) (PreH3 : (n = (string_length (str0)))) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : (all_ascii (sublist (0) ((i + 1 )) (str0)) )) (PreH8 : ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 ))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z))))))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z)))))))) ,
  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (CharArray.undef_full row_ptr (i + 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
|--
  “ (all_ascii (sublist (0) ((i + 1 )) (str0)) ) ” 
  &&  “ ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (valid_string str0 ) ” 
  &&  “ (((string_length (str0)) + 1 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str0))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ (all_ascii (sublist (0) ((i + 1 )) (str0)) ) ” 
  &&  “ ((Zlength ((sublist (0) ((i + 1 )) (str0)))) = (i + 1 )) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((sublist (0) ((i + 1 )) (str0))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (rows) ((@nil Z))) = (app ((sublist (0) ((k + 1 )) (str0))) ((cons (0) ((@nil Z))))))) ”
  &&  (CharArray.undef_full row_ptr (i + 1 ) )
  **  (CharArray.full str_pre (i + 1 ) (sublist (0) ((i + 1 )) (str0)) )
  **  (CharPtrArray2.full data i (sublist (0) (i) (rows)) )
  **  (((data + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_full (data + ((i + 1 ) * sizeof(PTR) ) ) ((n - i ) - 1 ) )
  **  (((row_ptr + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  ((out_size_pre) # Int  |-> n)
  **  (store_string str_pre str0 )
.

Definition p014_all_prefixes_partial_solve_wit_4 := p014_all_prefixes_partial_solve_wit_4_pure -> p014_all_prefixes_partial_solve_wit_4_aux.

Module Type VC_Correct.

Include char_array_Strategy_Correct.
Include ptr_array2_Strategy_Correct.

Axiom proof_of_p014_all_prefixes_safety_wit_1 : p014_all_prefixes_safety_wit_1.
Axiom proof_of_p014_all_prefixes_safety_wit_2 : p014_all_prefixes_safety_wit_2.
Axiom proof_of_p014_all_prefixes_safety_wit_3 : p014_all_prefixes_safety_wit_3.
Axiom proof_of_p014_all_prefixes_safety_wit_4 : p014_all_prefixes_safety_wit_4.
Axiom proof_of_p014_all_prefixes_safety_wit_5 : p014_all_prefixes_safety_wit_5.
Axiom proof_of_p014_all_prefixes_safety_wit_6 : p014_all_prefixes_safety_wit_6.
Axiom proof_of_p014_all_prefixes_safety_wit_7 : p014_all_prefixes_safety_wit_7.
Axiom proof_of_p014_all_prefixes_safety_wit_8 : p014_all_prefixes_safety_wit_8.
Axiom proof_of_p014_all_prefixes_safety_wit_9 : p014_all_prefixes_safety_wit_9.
Axiom proof_of_p014_all_prefixes_entail_wit_1 : p014_all_prefixes_entail_wit_1.
Axiom proof_of_p014_all_prefixes_entail_wit_2 : p014_all_prefixes_entail_wit_2.
Axiom proof_of_p014_all_prefixes_entail_wit_3 : p014_all_prefixes_entail_wit_3.
Axiom proof_of_p014_all_prefixes_entail_wit_4 : p014_all_prefixes_entail_wit_4.
Axiom proof_of_p014_all_prefixes_return_wit_1 : p014_all_prefixes_return_wit_1.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_1_pure : p014_all_prefixes_partial_solve_wit_1_pure.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_1 : p014_all_prefixes_partial_solve_wit_1.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_2_pure : p014_all_prefixes_partial_solve_wit_2_pure.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_2 : p014_all_prefixes_partial_solve_wit_2.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_3_pure : p014_all_prefixes_partial_solve_wit_3_pure.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_3 : p014_all_prefixes_partial_solve_wit_3.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_4_pure : p014_all_prefixes_partial_solve_wit_4_pure.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_4 : p014_all_prefixes_partial_solve_wit_4.

End VC_Correct.
