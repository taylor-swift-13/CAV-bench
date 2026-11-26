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
Require Import string_bridge.
Require Import p079_decimal_to_binary.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p079_decimal_to_binary -----*)

Definition p079_decimal_to_binary_safety_wit_1 := 
forall (decimal_pre: Z) ,
  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_2 := 
forall (decimal_pre: Z) ,
  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition p079_decimal_to_binary_safety_wit_3 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_full retval 6 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_4 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_full retval 6 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p079_decimal_to_binary_safety_wit_5 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 6 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p079_decimal_to_binary_safety_wit_6 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 6 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (98 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 98) ”
.

Definition p079_decimal_to_binary_safety_wit_7 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 6 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p079_decimal_to_binary_safety_wit_8 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 6 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p079_decimal_to_binary_safety_wit_9 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (2 + 1 ) 6 )
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p079_decimal_to_binary_safety_wit_10 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (2 + 1 ) 6 )
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p079_decimal_to_binary_safety_wit_11 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (3 + 1 ) 6 )
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p079_decimal_to_binary_safety_wit_12 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (3 + 1 ) 6 )
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (98 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 98) ”
.

Definition p079_decimal_to_binary_safety_wit_13 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (4 + 1 ) 6 )
  **  (((retval + (4 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p079_decimal_to_binary_safety_wit_14 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (4 + 1 ) 6 )
  **  (((retval + (4 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_15 := 
forall (decimal_pre: Z) ,
  “ (decimal_pre <> 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  ((( &( "bits" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_16 := 
forall (decimal_pre: Z) ,
  “ (decimal_pre <> 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_17 := 
forall (decimal_pre: Z) ,
  “ (decimal_pre <> 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_18 := 
forall (decimal_pre: Z) ,
  “ (decimal_pre <> 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_19 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_20 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x <= 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
|--
  “ False ”
.

Definition p079_decimal_to_binary_safety_wit_21 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
|--
  “ ((bits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits + 1 )) ”
.

Definition p079_decimal_to_binary_safety_wit_22 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p079_decimal_to_binary_safety_wit_23 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> (bits + 1 ))
|--
  “ ((x <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p079_decimal_to_binary_safety_wit_24 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> (bits + 1 ))
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p079_decimal_to_binary_entail_wit_1 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (5 + 1 ) 6 )
  **  (((retval + (5 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (4 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
|--
  EX (len: Z)  (out_l: (@list Z)) ,
  “ (out_l = (cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil))))))))))) ” 
  &&  “ (len = 5) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_79_spec decimal_pre out_l ) ”
  &&  (CharArray.full retval (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_entail_wit_2 := 
forall (decimal_pre: Z) ,
  “ (decimal_pre <> 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  emp
|--
  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (binary_count_state decimal_pre decimal_pre 0 ) ”
  &&  emp
.

Definition p079_decimal_to_binary_entail_wit_3 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  emp
|--
  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < (x ÷ 2 )) ” 
  &&  “ (0 <= (bits + 1 )) ” 
  &&  “ (binary_count_state decimal_pre (x ÷ 2 ) (bits + 1 ) ) ”
  &&  emp
.

Definition p079_decimal_to_binary_return_wit_1 := 
forall (decimal_pre: Z) (out_l_2: (@list Z)) (len_2: Z) (decimal: Z) (out_zero: Z) ,
  “ (out_l_2 = (cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil))))))))))) ” 
  &&  “ (len_2 = 5) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len_2)) -> ((Znth (k_2) (out_l_2) (0)) <> 0)) ” 
  &&  “ (1 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ ((Zlength (out_l_2)) = len_2) ” 
  &&  “ (problem_79_spec decimal out_l_2 ) ”
  &&  (CharArray.full out_zero (len_2 + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_79_spec decimal_pre out_l ) ”
  &&  (CharArray.full out_zero (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_partial_solve_wit_1_pure := 
forall (decimal_pre: Z) ,
  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
|--
  “ (6 > 0) ”
.

Definition p079_decimal_to_binary_partial_solve_wit_1_aux := 
forall (decimal_pre: Z) ,
  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  emp
|--
  “ (6 > 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  emp
.

Definition p079_decimal_to_binary_partial_solve_wit_1 := p079_decimal_to_binary_partial_solve_wit_1_pure -> p079_decimal_to_binary_partial_solve_wit_1_aux.

Definition p079_decimal_to_binary_partial_solve_wit_2 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_full retval 6 )
|--
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 6 )
.

Definition p079_decimal_to_binary_partial_solve_wit_3 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 6 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
|--
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 6 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
.

Definition p079_decimal_to_binary_partial_solve_wit_4 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 6 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
|--
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (((retval + (2 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 2 (1 + 1 ) 6 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
.

Definition p079_decimal_to_binary_partial_solve_wit_5 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (2 + 1 ) 6 )
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
|--
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (((retval + (3 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 3 (2 + 1 ) 6 )
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
.

Definition p079_decimal_to_binary_partial_solve_wit_6 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (3 + 1 ) 6 )
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
|--
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (((retval + (4 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 4 (3 + 1 ) 6 )
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
.

Definition p079_decimal_to_binary_partial_solve_wit_7 := 
forall (decimal_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (CharArray.undef_seg retval (4 + 1 ) 6 )
  **  (((retval + (4 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
|--
  “ (retval <> 0) ” 
  &&  “ (decimal_pre = 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  (((retval + (5 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 5 (4 + 1 ) 6 )
  **  (((retval + (4 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (3 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p079_decimal_to_binary_safety_wit_1 : p079_decimal_to_binary_safety_wit_1.
Axiom proof_of_p079_decimal_to_binary_safety_wit_2 : p079_decimal_to_binary_safety_wit_2.
Axiom proof_of_p079_decimal_to_binary_safety_wit_3 : p079_decimal_to_binary_safety_wit_3.
Axiom proof_of_p079_decimal_to_binary_safety_wit_4 : p079_decimal_to_binary_safety_wit_4.
Axiom proof_of_p079_decimal_to_binary_safety_wit_5 : p079_decimal_to_binary_safety_wit_5.
Axiom proof_of_p079_decimal_to_binary_safety_wit_6 : p079_decimal_to_binary_safety_wit_6.
Axiom proof_of_p079_decimal_to_binary_safety_wit_7 : p079_decimal_to_binary_safety_wit_7.
Axiom proof_of_p079_decimal_to_binary_safety_wit_8 : p079_decimal_to_binary_safety_wit_8.
Axiom proof_of_p079_decimal_to_binary_safety_wit_9 : p079_decimal_to_binary_safety_wit_9.
Axiom proof_of_p079_decimal_to_binary_safety_wit_10 : p079_decimal_to_binary_safety_wit_10.
Axiom proof_of_p079_decimal_to_binary_safety_wit_11 : p079_decimal_to_binary_safety_wit_11.
Axiom proof_of_p079_decimal_to_binary_safety_wit_12 : p079_decimal_to_binary_safety_wit_12.
Axiom proof_of_p079_decimal_to_binary_safety_wit_13 : p079_decimal_to_binary_safety_wit_13.
Axiom proof_of_p079_decimal_to_binary_safety_wit_14 : p079_decimal_to_binary_safety_wit_14.
Axiom proof_of_p079_decimal_to_binary_safety_wit_15 : p079_decimal_to_binary_safety_wit_15.
Axiom proof_of_p079_decimal_to_binary_safety_wit_16 : p079_decimal_to_binary_safety_wit_16.
Axiom proof_of_p079_decimal_to_binary_safety_wit_17 : p079_decimal_to_binary_safety_wit_17.
Axiom proof_of_p079_decimal_to_binary_safety_wit_18 : p079_decimal_to_binary_safety_wit_18.
Axiom proof_of_p079_decimal_to_binary_safety_wit_19 : p079_decimal_to_binary_safety_wit_19.
Axiom proof_of_p079_decimal_to_binary_safety_wit_20 : p079_decimal_to_binary_safety_wit_20.
Axiom proof_of_p079_decimal_to_binary_safety_wit_21 : p079_decimal_to_binary_safety_wit_21.
Axiom proof_of_p079_decimal_to_binary_safety_wit_22 : p079_decimal_to_binary_safety_wit_22.
Axiom proof_of_p079_decimal_to_binary_safety_wit_23 : p079_decimal_to_binary_safety_wit_23.
Axiom proof_of_p079_decimal_to_binary_safety_wit_24 : p079_decimal_to_binary_safety_wit_24.
Axiom proof_of_p079_decimal_to_binary_entail_wit_1 : p079_decimal_to_binary_entail_wit_1.
Axiom proof_of_p079_decimal_to_binary_entail_wit_2 : p079_decimal_to_binary_entail_wit_2.
Axiom proof_of_p079_decimal_to_binary_entail_wit_3 : p079_decimal_to_binary_entail_wit_3.
Axiom proof_of_p079_decimal_to_binary_return_wit_1 : p079_decimal_to_binary_return_wit_1.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_1_pure : p079_decimal_to_binary_partial_solve_wit_1_pure.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_1 : p079_decimal_to_binary_partial_solve_wit_1.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_2 : p079_decimal_to_binary_partial_solve_wit_2.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_3 : p079_decimal_to_binary_partial_solve_wit_3.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_4 : p079_decimal_to_binary_partial_solve_wit_4.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_5 : p079_decimal_to_binary_partial_solve_wit_5.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_6 : p079_decimal_to_binary_partial_solve_wit_6.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_7 : p079_decimal_to_binary_partial_solve_wit_7.

End VC_Correct.
