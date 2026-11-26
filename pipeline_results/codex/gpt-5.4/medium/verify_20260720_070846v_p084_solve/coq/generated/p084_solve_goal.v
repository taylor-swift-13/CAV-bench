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
Require Import p084_solve.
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

(*----- Function fill_zero_chars -----*)

Definition fill_zero_chars_safety_wit_1 := 
forall (n_pre: Z) (a_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (CharArray.undef_full a_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_zero_chars_safety_wit_2 := 
forall (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (CharArray.full a_pre i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg a_pre i n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_zero_chars_safety_wit_3 := 
forall (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg a_pre (i + 1 ) n_pre )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fill_zero_chars_entail_wit_1 := 
forall (n_pre: Z) (a_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.undef_full a_pre n_pre )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg a_pre 0 n_pre )
.

Definition fill_zero_chars_entail_wit_2 := 
forall (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg a_pre (i + 1 ) n_pre )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg a_pre (i + 1 ) n_pre )
.

Definition fill_zero_chars_return_wit_1 := 
forall (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg a_pre i n_pre )
|--
  (CharArray.full a_pre n_pre (repeat_Z (0) (n_pre)) )
.

Definition fill_zero_chars_partial_solve_wit_1 := 
forall (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg a_pre i n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (((a_pre + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i a_pre i i n_pre )
  **  (CharArray.full a_pre i (repeat_Z (0) (i)) )
.

(*----- Function write_binary_chars -----*)

Definition write_binary_chars_safety_wit_1 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (num: Z) (bits: Z) ,
  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 < num) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) (bits) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_binary_chars_safety_wit_2 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (num: Z) (bits: Z) ,
  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_binary_chars_safety_wit_3 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (num: Z) (bits: Z) ,
  “ (num <= 0) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 < num) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) (bits) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ False ”
.

Definition write_binary_chars_safety_wit_4 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (num: Z) (bits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ False ”
.

Definition write_binary_chars_safety_wit_5 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (num: Z) (bits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 < num) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) (bits) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ ((bits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits - 1 )) ”
.

Definition write_binary_chars_safety_wit_6 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (num: Z) (bits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 < num) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) (bits) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition write_binary_chars_safety_wit_7 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (bits: Z) (num: Z) ,
  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
.

Definition write_binary_chars_safety_wit_8 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (bits: Z) (num: Z) ,
  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition write_binary_chars_safety_wit_9 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (bits: Z) (num: Z) ,
  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition write_binary_chars_safety_wit_10 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (bits: Z) (num: Z) ,
  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition write_binary_chars_safety_wit_11 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (bits: Z) (num: Z) ,
  “ (0 <= (total_pre + 1 )) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (replace_Znth (bits) ((48 + (num % ( 2 ) ) )) ((app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition write_binary_chars_safety_wit_12 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (bits: Z) (num: Z) ,
  “ (0 <= (total_pre + 1 )) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (replace_Znth (bits) ((48 + (num % ( 2 ) ) )) ((app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "total" ) )) # Int  |-> total_pre)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition write_binary_chars_entail_wit_1 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) ,
  “ (out_pre <> 0) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (total_pre))) ((cons (0) (nil)))) )
|--
  (“ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= total_pre) ” 
  &&  “ (total_pre <= total_pre) ” 
  &&  “ (0 <= num_pre) ” 
  &&  “ (num_pre <= num_pre) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ ((binary_chars_of_nonneg (num_pre)) = (sublist (0) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (total_pre))) ((app ((sublist (total_pre) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) ))
  ||
  (“ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= total_pre) ” 
  &&  “ (total_pre <= total_pre) ” 
  &&  “ (0 <= num_pre) ” 
  &&  “ (num_pre <= num_pre) ” 
  &&  “ (num_pre = 0) ” 
  &&  “ (total_pre = 0) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (total_pre))) ((app ((sublist (total_pre) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) ))
.

Definition write_binary_chars_entail_wit_2 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (num: Z) (bits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 < num) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) (bits) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= (bits - 1 )) ” 
  &&  “ ((bits - 1 ) < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ (((bits - 1 ) + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) (((bits - 1 ) + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (((bits - 1 ) + 1 )))) ((app ((sublist (((bits - 1 ) + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
.

Definition write_binary_chars_entail_wit_3 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (bits: Z) (num: Z) ,
  “ (0 <= (total_pre + 1 )) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (replace_Znth (bits) ((48 + (num % ( 2 ) ) )) ((app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))))) )
|--
  (“ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ ((num ÷ 2 ) <= num_pre) ” 
  &&  “ (0 < (num ÷ 2 )) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg ((num ÷ 2 )))))) ” 
  &&  “ ((binary_chars_of_nonneg ((num ÷ 2 ))) = (sublist (0) (bits) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) ))
  ||
  (“ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ ((num ÷ 2 ) <= num_pre) ” 
  &&  “ ((num ÷ 2 ) = 0) ” 
  &&  “ (bits = 0) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) ))
.

Definition write_binary_chars_return_wit_1 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (num: Z) (bits: Z) ,
  “ (num <= 0) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) (bits))) ((app ((sublist (bits) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  (CharArray.full out_pre (total_pre + 1 ) (app ((binary_chars_of_nonneg (num_pre))) ((cons (0) (nil)))) )
.

Definition write_binary_chars_partial_solve_wit_1 := 
forall (num_pre: Z) (total_pre: Z) (out_pre: Z) (bits: Z) (num: Z) ,
  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (CharArray.full out_pre (total_pre + 1 ) (app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
|--
  “ (0 <= (total_pre + 1 )) ” 
  &&  “ (0 < num_pre) ” 
  &&  “ (num_pre <= 36) ” 
  &&  “ (total_pre = (Zlength ((binary_chars_of_nonneg (num_pre))))) ” 
  &&  “ (total_pre < INT_MAX) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < (total_pre + 1 )) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= num_pre) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (48 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 49) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ ((binary_chars_of_nonneg (num)) = (sublist (0) ((bits + 1 )) ((binary_chars_of_nonneg (num_pre))))) ”
  &&  (((out_pre + (bits * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out_pre bits 0 (total_pre + 1 ) (app ((repeat_Z (0) ((bits + 1 )))) ((app ((sublist ((bits + 1 )) (total_pre) ((binary_chars_of_nonneg (num_pre))))) ((cons (0) (nil)))))) )
.

(*----- Function p084_solve -----*)

Definition p084_solve_safety_wit_1 := 
forall (N_pre: Z) ,
  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_2 := 
forall (N_pre: Z) ,
  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_3 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_4 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_5 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_6 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_7 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_8 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_9 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "bits" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_10 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_11 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_12 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_13 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_14 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_15 := 
forall (N_pre: Z) (out: Z) (i: Z) (len: Z) (total: Z) (t: Z) (bits: Z) (num: Z) (sum: Z) (x: Z) ,
  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= N_pre) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (digit_sum_decimal (x)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_16 := 
forall (N_pre: Z) (out: Z) (i: Z) (len: Z) (total: Z) (t: Z) (bits: Z) (num: Z) (sum: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= N_pre) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (digit_sum_decimal (x)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((sum + (x % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (x % ( 10 ) ) )) ”
.

Definition p084_solve_safety_wit_17 := 
forall (N_pre: Z) (out: Z) (i: Z) (len: Z) (total: Z) (t: Z) (bits: Z) (num: Z) (sum: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= N_pre) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (digit_sum_decimal (x)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((x <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p084_solve_safety_wit_18 := 
forall (N_pre: Z) (out: Z) (i: Z) (len: Z) (total: Z) (t: Z) (bits: Z) (num: Z) (sum: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= N_pre) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (digit_sum_decimal (x)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p084_solve_safety_wit_19 := 
forall (N_pre: Z) (out: Z) (i: Z) (len: Z) (total: Z) (t: Z) (bits: Z) (num: Z) (sum: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= N_pre) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (digit_sum_decimal (x)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (x % ( 10 ) ) ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((x <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p084_solve_safety_wit_20 := 
forall (N_pre: Z) (out: Z) (i: Z) (len: Z) (total: Z) (t: Z) (bits: Z) (num: Z) (sum: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= N_pre) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (digit_sum_decimal (x)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (x % ( 10 ) ) ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p084_solve_safety_wit_21 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (bits: Z) (t: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (0 < sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_22 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (bits: Z) (t: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (sum = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (0 < sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ False ”
.

Definition p084_solve_safety_wit_23 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_24 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 < t) ” 
  &&  “ ((bits + (Zlength ((binary_chars_of_nonneg (t)))) ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_25 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ False ”
.

Definition p084_solve_safety_wit_26 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (t <= 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 < t) ” 
  &&  “ ((bits + (Zlength ((binary_chars_of_nonneg (t)))) ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ False ”
.

Definition p084_solve_safety_wit_27 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 < t) ” 
  &&  “ ((bits + (Zlength ((binary_chars_of_nonneg (t)))) ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((bits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits + 1 )) ”
.

Definition p084_solve_safety_wit_28 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 < t) ” 
  &&  “ ((bits + (Zlength ((binary_chars_of_nonneg (t)))) ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_29 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 < t) ” 
  &&  “ ((bits + (Zlength ((binary_chars_of_nonneg (t)))) ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "bits" ) )) # Int  |-> (bits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_30 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 < t) ” 
  &&  “ ((bits + (Zlength ((binary_chars_of_nonneg (t)))) ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "bits" ) )) # Int  |-> (bits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_31 := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((bits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits + 1 )) ”
.

Definition p084_solve_safety_wit_32 := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_entail_wit_1 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  emp
|--
  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= N_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + (digit_sum_decimal (N_pre)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  emp
.

Definition p084_solve_entail_wit_2 := 
forall (N_pre: Z) (out: Z) (i: Z) (len: Z) (total: Z) (t: Z) (bits: Z) (num: Z) (sum: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= N_pre) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (digit_sum_decimal (x)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  emp
|--
  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= (x ÷ 10 )) ” 
  &&  “ ((x ÷ 10 ) <= N_pre) ” 
  &&  “ (0 <= (sum + (x % ( 10 ) ) )) ” 
  &&  “ (((sum + (x % ( 10 ) ) ) + (digit_sum_decimal ((x ÷ 10 ))) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  emp
.

Definition p084_solve_entail_wit_3 := 
forall (N_pre: Z) (out: Z) (i: Z) (len: Z) (total: Z) (t: Z) (bits: Z) (num: Z) (sum: Z) (x: Z) ,
  “ (x <= 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= N_pre) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (digit_sum_decimal (x)) ) = (digit_sum_decimal (N_pre))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  emp
|--
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (0 < sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  emp
.

Definition p084_solve_entail_wit_4 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (bits: Z) (t: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (sum <> 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (0 < sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  emp
|--
  (“ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (sum))))) ”
  &&  emp)
  ||
  (“ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (0 < sum) ” 
  &&  “ ((bits + (Zlength ((binary_chars_of_nonneg (sum)))) ) = (Zlength ((binary_chars_of_nonneg (sum))))) ”
  &&  emp)
.

Definition p084_solve_entail_wit_5 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 < t) ” 
  &&  “ ((bits + (Zlength ((binary_chars_of_nonneg (t)))) ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  emp
|--
  (“ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= (bits + 1 )) ” 
  &&  “ (0 <= (t ÷ 2 )) ” 
  &&  “ ((t ÷ 2 ) = 0) ” 
  &&  “ ((bits + 1 ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  emp)
  ||
  (“ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= (bits + 1 )) ” 
  &&  “ (0 <= (t ÷ 2 )) ” 
  &&  “ (0 < (t ÷ 2 )) ” 
  &&  “ (((bits + 1 ) + (Zlength ((binary_chars_of_nonneg ((t ÷ 2 ))))) ) = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  emp)
.

Definition p084_solve_entail_wit_6 := 
forall (N_pre: Z) (t: Z) (bits: Z) (out: Z) (i: Z) (len: Z) (total: Z) (num: Z) (x: Z) (sum: Z) ,
  “ (t <= 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ”
  &&  emp
|--
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  emp
.

Definition p084_solve_entail_wit_7 := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  (CharArray.full retval (bits + 1 ) (repeat_Z (0) ((bits + 1 ))) )
|--
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (sum <= 36) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = bits) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (sum))))) ” 
  &&  “ ((bits + 1 ) = (bits + 1 )) ” 
  &&  “ (i = 0) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.full retval (bits + 1 ) (app ((repeat_Z (0) (bits))) ((cons (0) (nil)))) )
.

Definition p084_solve_return_wit_1 := 
forall (N_pre: Z) (bits: (@list Z)) (sum: Z) (x: Z) (num: Z) (t: Z) (bits_2: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (sum <= 36) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits_2 = total) ” 
  &&  “ (total = (Zlength ((binary_chars_of_nonneg (sum))))) ” 
  &&  “ (len = (total + 1 )) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app ((binary_chars_of_nonneg (num))) ((cons (0) (nil)))) )
|--
  “ (bits = (binary_chars_of_nonneg ((digit_sum_decimal (N_pre))))) ” 
  &&  “ (1 <= (Zlength (bits))) ” 
  &&  “ ((Zlength (bits)) <= 6) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (bits)))) -> (((Znth (k) (bits) (0)) = 48) \/ ((Znth (k) (bits) (0)) = 49))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (bits)))) -> ((Znth (k_2) (bits) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((Zlength (bits)) + 1 ) (app (bits) ((cons (0) (nil)))) )
.

Definition p084_solve_return_wit_2 := 
forall (N_pre: Z) (bits: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (bits = (binary_chars_of_nonneg ((digit_sum_decimal (N_pre))))) ” 
  &&  “ (1 <= (Zlength (bits))) ” 
  &&  “ ((Zlength (bits)) <= 6) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (bits)))) -> (((Znth (k) (bits) (0)) = 48) \/ ((Znth (k) (bits) (0)) = 49))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (bits)))) -> ((Znth (k_2) (bits) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.full retval ((Zlength (bits)) + 1 ) (app (bits) ((cons (0) (nil)))) )
.

Definition p084_solve_partial_solve_wit_1_pure := 
forall (N_pre: Z) ,
  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (2 > 0) ” 
  &&  “ (2 < INT_MAX) ”
.

Definition p084_solve_partial_solve_wit_1_aux := 
forall (N_pre: Z) ,
  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  emp
|--
  “ (2 > 0) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_1 := p084_solve_partial_solve_wit_1_pure -> p084_solve_partial_solve_wit_1_aux.

Definition p084_solve_partial_solve_wit_2 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 2 )
.

Definition p084_solve_partial_solve_wit_3 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
.

Definition p084_solve_partial_solve_wit_4_pure := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "len" ) )) # Int  |-> (bits + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((bits + 1 ) < INT_MAX) ” 
  &&  “ ((bits + 1 ) > 0) ”
.

Definition p084_solve_partial_solve_wit_4_aux := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  emp
|--
  “ ((bits + 1 ) < INT_MAX) ” 
  &&  “ ((bits + 1 ) > 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_4 := p084_solve_partial_solve_wit_4_pure -> p084_solve_partial_solve_wit_4_aux.

Definition p084_solve_partial_solve_wit_5_pure := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  (CharArray.undef_full retval (bits + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "len" ) )) # Int  |-> (bits + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (0 <= (bits + 1 )) ” 
  &&  “ ((bits + 1 ) < INT_MAX) ” 
  &&  “ (((Zlength ((binary_chars_of_nonneg (num)))) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((Zlength ((binary_chars_of_nonneg (num)))) + 1 )) ”
.

Definition p084_solve_partial_solve_wit_5_aux := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  (CharArray.undef_full retval (bits + 1 ) )
|--
  “ (0 <= (bits + 1 )) ” 
  &&  “ ((bits + 1 ) < INT_MAX) ” 
  &&  “ (((Zlength ((binary_chars_of_nonneg (num)))) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((Zlength ((binary_chars_of_nonneg (num)))) + 1 )) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (total = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  (CharArray.undef_full retval (bits + 1 ) )
.

Definition p084_solve_partial_solve_wit_5 := p084_solve_partial_solve_wit_5_pure -> p084_solve_partial_solve_wit_5_aux.

Definition p084_solve_partial_solve_wit_6_pure := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (sum <= 36) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (total = (Zlength ((binary_chars_of_nonneg (sum))))) ” 
  &&  “ (len = (total + 1 )) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (total))) ((cons (0) (nil)))) )
|--
  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 36) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((binary_chars_of_nonneg (num))))) ”
.

Definition p084_solve_partial_solve_wit_6_aux := 
forall (N_pre: Z) (sum: Z) (x: Z) (num: Z) (t: Z) (bits: Z) (total: Z) (len: Z) (i: Z) (out: Z) ,
  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (sum <= 36) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (total = (Zlength ((binary_chars_of_nonneg (sum))))) ” 
  &&  “ (len = (total + 1 )) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (total))) ((cons (0) (nil)))) )
|--
  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 36) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((binary_chars_of_nonneg (num))))) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = (digit_sum_decimal (N_pre))) ” 
  &&  “ (sum <= 36) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (total = (Zlength ((binary_chars_of_nonneg (sum))))) ” 
  &&  “ (len = (total + 1 )) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (total))) ((cons (0) (nil)))) )
.

Definition p084_solve_partial_solve_wit_6 := p084_solve_partial_solve_wit_6_pure -> p084_solve_partial_solve_wit_6_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_fill_zero_chars_safety_wit_1 : fill_zero_chars_safety_wit_1.
Axiom proof_of_fill_zero_chars_safety_wit_2 : fill_zero_chars_safety_wit_2.
Axiom proof_of_fill_zero_chars_safety_wit_3 : fill_zero_chars_safety_wit_3.
Axiom proof_of_fill_zero_chars_entail_wit_1 : fill_zero_chars_entail_wit_1.
Axiom proof_of_fill_zero_chars_entail_wit_2 : fill_zero_chars_entail_wit_2.
Axiom proof_of_fill_zero_chars_return_wit_1 : fill_zero_chars_return_wit_1.
Axiom proof_of_fill_zero_chars_partial_solve_wit_1 : fill_zero_chars_partial_solve_wit_1.
Axiom proof_of_write_binary_chars_safety_wit_1 : write_binary_chars_safety_wit_1.
Axiom proof_of_write_binary_chars_safety_wit_2 : write_binary_chars_safety_wit_2.
Axiom proof_of_write_binary_chars_safety_wit_3 : write_binary_chars_safety_wit_3.
Axiom proof_of_write_binary_chars_safety_wit_4 : write_binary_chars_safety_wit_4.
Axiom proof_of_write_binary_chars_safety_wit_5 : write_binary_chars_safety_wit_5.
Axiom proof_of_write_binary_chars_safety_wit_6 : write_binary_chars_safety_wit_6.
Axiom proof_of_write_binary_chars_safety_wit_7 : write_binary_chars_safety_wit_7.
Axiom proof_of_write_binary_chars_safety_wit_8 : write_binary_chars_safety_wit_8.
Axiom proof_of_write_binary_chars_safety_wit_9 : write_binary_chars_safety_wit_9.
Axiom proof_of_write_binary_chars_safety_wit_10 : write_binary_chars_safety_wit_10.
Axiom proof_of_write_binary_chars_safety_wit_11 : write_binary_chars_safety_wit_11.
Axiom proof_of_write_binary_chars_safety_wit_12 : write_binary_chars_safety_wit_12.
Axiom proof_of_write_binary_chars_entail_wit_1 : write_binary_chars_entail_wit_1.
Axiom proof_of_write_binary_chars_entail_wit_2 : write_binary_chars_entail_wit_2.
Axiom proof_of_write_binary_chars_entail_wit_3 : write_binary_chars_entail_wit_3.
Axiom proof_of_write_binary_chars_return_wit_1 : write_binary_chars_return_wit_1.
Axiom proof_of_write_binary_chars_partial_solve_wit_1 : write_binary_chars_partial_solve_wit_1.
Axiom proof_of_p084_solve_safety_wit_1 : p084_solve_safety_wit_1.
Axiom proof_of_p084_solve_safety_wit_2 : p084_solve_safety_wit_2.
Axiom proof_of_p084_solve_safety_wit_3 : p084_solve_safety_wit_3.
Axiom proof_of_p084_solve_safety_wit_4 : p084_solve_safety_wit_4.
Axiom proof_of_p084_solve_safety_wit_5 : p084_solve_safety_wit_5.
Axiom proof_of_p084_solve_safety_wit_6 : p084_solve_safety_wit_6.
Axiom proof_of_p084_solve_safety_wit_7 : p084_solve_safety_wit_7.
Axiom proof_of_p084_solve_safety_wit_8 : p084_solve_safety_wit_8.
Axiom proof_of_p084_solve_safety_wit_9 : p084_solve_safety_wit_9.
Axiom proof_of_p084_solve_safety_wit_10 : p084_solve_safety_wit_10.
Axiom proof_of_p084_solve_safety_wit_11 : p084_solve_safety_wit_11.
Axiom proof_of_p084_solve_safety_wit_12 : p084_solve_safety_wit_12.
Axiom proof_of_p084_solve_safety_wit_13 : p084_solve_safety_wit_13.
Axiom proof_of_p084_solve_safety_wit_14 : p084_solve_safety_wit_14.
Axiom proof_of_p084_solve_safety_wit_15 : p084_solve_safety_wit_15.
Axiom proof_of_p084_solve_safety_wit_16 : p084_solve_safety_wit_16.
Axiom proof_of_p084_solve_safety_wit_17 : p084_solve_safety_wit_17.
Axiom proof_of_p084_solve_safety_wit_18 : p084_solve_safety_wit_18.
Axiom proof_of_p084_solve_safety_wit_19 : p084_solve_safety_wit_19.
Axiom proof_of_p084_solve_safety_wit_20 : p084_solve_safety_wit_20.
Axiom proof_of_p084_solve_safety_wit_21 : p084_solve_safety_wit_21.
Axiom proof_of_p084_solve_safety_wit_22 : p084_solve_safety_wit_22.
Axiom proof_of_p084_solve_safety_wit_23 : p084_solve_safety_wit_23.
Axiom proof_of_p084_solve_safety_wit_24 : p084_solve_safety_wit_24.
Axiom proof_of_p084_solve_safety_wit_25 : p084_solve_safety_wit_25.
Axiom proof_of_p084_solve_safety_wit_26 : p084_solve_safety_wit_26.
Axiom proof_of_p084_solve_safety_wit_27 : p084_solve_safety_wit_27.
Axiom proof_of_p084_solve_safety_wit_28 : p084_solve_safety_wit_28.
Axiom proof_of_p084_solve_safety_wit_29 : p084_solve_safety_wit_29.
Axiom proof_of_p084_solve_safety_wit_30 : p084_solve_safety_wit_30.
Axiom proof_of_p084_solve_safety_wit_31 : p084_solve_safety_wit_31.
Axiom proof_of_p084_solve_safety_wit_32 : p084_solve_safety_wit_32.
Axiom proof_of_p084_solve_entail_wit_1 : p084_solve_entail_wit_1.
Axiom proof_of_p084_solve_entail_wit_2 : p084_solve_entail_wit_2.
Axiom proof_of_p084_solve_entail_wit_3 : p084_solve_entail_wit_3.
Axiom proof_of_p084_solve_entail_wit_4 : p084_solve_entail_wit_4.
Axiom proof_of_p084_solve_entail_wit_5 : p084_solve_entail_wit_5.
Axiom proof_of_p084_solve_entail_wit_6 : p084_solve_entail_wit_6.
Axiom proof_of_p084_solve_entail_wit_7 : p084_solve_entail_wit_7.
Axiom proof_of_p084_solve_return_wit_1 : p084_solve_return_wit_1.
Axiom proof_of_p084_solve_return_wit_2 : p084_solve_return_wit_2.
Axiom proof_of_p084_solve_partial_solve_wit_1_pure : p084_solve_partial_solve_wit_1_pure.
Axiom proof_of_p084_solve_partial_solve_wit_1 : p084_solve_partial_solve_wit_1.
Axiom proof_of_p084_solve_partial_solve_wit_2 : p084_solve_partial_solve_wit_2.
Axiom proof_of_p084_solve_partial_solve_wit_3 : p084_solve_partial_solve_wit_3.
Axiom proof_of_p084_solve_partial_solve_wit_4_pure : p084_solve_partial_solve_wit_4_pure.
Axiom proof_of_p084_solve_partial_solve_wit_4 : p084_solve_partial_solve_wit_4.
Axiom proof_of_p084_solve_partial_solve_wit_5_pure : p084_solve_partial_solve_wit_5_pure.
Axiom proof_of_p084_solve_partial_solve_wit_5 : p084_solve_partial_solve_wit_5.
Axiom proof_of_p084_solve_partial_solve_wit_6_pure : p084_solve_partial_solve_wit_6_pure.
Axiom proof_of_p084_solve_partial_solve_wit_6 : p084_solve_partial_solve_wit_6.

End VC_Correct.
