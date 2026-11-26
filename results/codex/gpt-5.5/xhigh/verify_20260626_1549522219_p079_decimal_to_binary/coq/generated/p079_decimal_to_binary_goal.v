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
Require Import base_conversion_lib.
Require Import binary_digits_lib.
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
  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ ((bits + x ) <= decimal_pre) ” 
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
  “ (x > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ ((bits + x ) <= decimal_pre) ” 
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

Definition p079_decimal_to_binary_safety_wit_21 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ ((bits + x ) <= decimal_pre) ” 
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

Definition p079_decimal_to_binary_safety_wit_22 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ ((bits + x ) <= decimal_pre) ” 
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

Definition p079_decimal_to_binary_safety_wit_23 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ ((bits + x ) <= decimal_pre) ” 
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

Definition p079_decimal_to_binary_safety_wit_24 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((total + 5 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + 5 )) ”
.

Definition p079_decimal_to_binary_safety_wit_25 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p079_decimal_to_binary_safety_wit_26 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.undef_full retval (total + 5 ) )
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_27 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.undef_full retval (total + 5 ) )
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p079_decimal_to_binary_safety_wit_28 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) (total + 5 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p079_decimal_to_binary_safety_wit_29 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) (total + 5 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (98 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 98) ”
.

Definition p079_decimal_to_binary_safety_wit_30 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) (total + 5 ) )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_31 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (i < total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
  **  (CharArray.undef_seg out (i + 2 ) (total + 5 ) )
|--
  “ ((i + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition p079_decimal_to_binary_safety_wit_32 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (i < total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
  **  (CharArray.undef_seg out (i + 2 ) (total + 5 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p079_decimal_to_binary_safety_wit_33 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (i < total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
  **  (CharArray.undef_seg out (i + 2 ) (total + 5 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_34 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (0 <= (i + 2 )) ” 
  &&  “ (i < total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  (CharArray.full out ((i + 2 ) + 1 ) (app ((app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((i + 2 ) + 1 ) (total + 5 ) )
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p079_decimal_to_binary_safety_wit_35 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (0 <= (i + 2 )) ” 
  &&  “ (i < total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  (CharArray.full out ((i + 2 ) + 1 ) (app ((app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((i + 2 ) + 1 ) (total + 5 ) )
  **  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p079_decimal_to_binary_safety_wit_36 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (i >= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
  **  (CharArray.undef_seg out (i + 2 ) (total + 5 ) )
|--
  “ ((total + 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + 4 )) ”
.

Definition p079_decimal_to_binary_safety_wit_37 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (i >= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
  **  (CharArray.undef_seg out (i + 2 ) (total + 5 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p079_decimal_to_binary_safety_wit_38 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (i >= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
  **  (CharArray.undef_seg out (i + 2 ) (total + 5 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_39 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 4 ) )
  **  (CharArray.seg out (total + 4 ) (total + 5 ) (cons (0) (nil)) )
|--
  “ ((total + 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + 3 )) ”
.

Definition p079_decimal_to_binary_safety_wit_40 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 4 ) )
  **  (CharArray.seg out (total + 4 ) (total + 5 ) (cons (0) (nil)) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p079_decimal_to_binary_safety_wit_41 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 4 ) )
  **  (CharArray.seg out (total + 4 ) (total + 5 ) (cons (0) (nil)) )
|--
  “ (98 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 98) ”
.

Definition p079_decimal_to_binary_safety_wit_42 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 3 ) )
  **  (CharArray.seg out (total + 3 ) (total + 5 ) (cons (98) ((cons (0) (nil)))) )
|--
  “ ((total + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + 2 )) ”
.

Definition p079_decimal_to_binary_safety_wit_43 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 3 ) )
  **  (CharArray.seg out (total + 3 ) (total + 5 ) (cons (98) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p079_decimal_to_binary_safety_wit_44 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 3 ) )
  **  (CharArray.seg out (total + 3 ) (total + 5 ) (cons (98) ((cons (0) (nil)))) )
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p079_decimal_to_binary_safety_wit_45 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre decimal_pre bits out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((total + 5 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + 5 )) ”
.

Definition p079_decimal_to_binary_safety_wit_46 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre decimal_pre bits out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p079_decimal_to_binary_safety_wit_47 := 
forall (decimal_pre: Z) (out: Z) (out_l: (@list Z)) (bits: Z) (num: Z) (total: Z) (i: Z) (x: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (1 <= bits)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num bits out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p079_decimal_to_binary_safety_wit_48 := 
forall (decimal_pre: Z) (out: Z) (out_l: (@list Z)) (bits: Z) (num: Z) (total: Z) (i: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (1 <= bits)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num bits out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((bits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits - 1 )) ”
.

Definition p079_decimal_to_binary_safety_wit_49 := 
forall (decimal_pre: Z) (out: Z) (out_l: (@list Z)) (bits: Z) (num: Z) (total: Z) (i: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (1 <= bits)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num bits out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p079_decimal_to_binary_safety_wit_50 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((bits + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits + 2 )) ”
.

Definition p079_decimal_to_binary_safety_wit_51 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p079_decimal_to_binary_safety_wit_52 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
.

Definition p079_decimal_to_binary_safety_wit_53 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p079_decimal_to_binary_safety_wit_54 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p079_decimal_to_binary_safety_wit_55 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p079_decimal_to_binary_safety_wit_56 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre (num ÷ 2 ) bits out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p079_decimal_to_binary_safety_wit_57 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre (num ÷ 2 ) bits out_l ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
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
  “ (decimal_pre = 0) ” 
  &&  “ (problem_79_spec decimal_pre (cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil)))))))))) ) ” 
  &&  “ ((Zlength ((cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil)))))))))))) = 5) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 5)) -> ((Znth (k) ((cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil))))))))))) (0)) <> 0)) ”
  &&  (CharArray.full retval 6 (app ((cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil))))))))))) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_entail_wit_2 := 
forall (decimal_pre: Z) ,
  “ (decimal_pre <> 0) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (problem_79_pre decimal_pre ) ”
  &&  emp
|--
  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + decimal_pre ) <= decimal_pre) ” 
  &&  “ (binary_count_state decimal_pre decimal_pre 0 ) ”
  &&  emp
.

Definition p079_decimal_to_binary_entail_wit_3 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ ((bits + x ) <= decimal_pre) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  emp
|--
  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= (x ÷ 2 )) ” 
  &&  “ (0 <= (bits + 1 )) ” 
  &&  “ (((bits + 1 ) + (x ÷ 2 ) ) <= decimal_pre) ” 
  &&  “ (binary_count_state decimal_pre (x ÷ 2 ) (bits + 1 ) ) ”
  &&  emp
.

Definition p079_decimal_to_binary_entail_wit_4 := 
forall (decimal_pre: Z) (bits: Z) (x: Z) (out: Z) (i: Z) (total: Z) ,
  “ (x <= 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= bits) ” 
  &&  “ ((bits + x ) <= decimal_pre) ” 
  &&  “ (binary_count_state decimal_pre x bits ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (bits = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= decimal_pre) ” 
  &&  “ ((bits + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 bits ) ”
  &&  emp
.

Definition p079_decimal_to_binary_entail_wit_5 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) (total + 5 ) )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
|--
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= total) ”
  &&  (CharArray.full retval (0 + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (0)))) )
  **  (CharArray.undef_seg retval (0 + 2 ) (total + 5 ) )
.

Definition p079_decimal_to_binary_entail_wit_6 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (0 <= (i + 2 )) ” 
  &&  “ (i < total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  (CharArray.full out ((i + 2 ) + 1 ) (app ((app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((i + 2 ) + 1 ) (total + 5 ) )
|--
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= total) ”
  &&  (CharArray.full out ((i + 1 ) + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) ((i + 1 ))))) )
  **  (CharArray.undef_seg out ((i + 1 ) + 2 ) (total + 5 ) )
.

Definition p079_decimal_to_binary_entail_wit_7 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (0 <= (i + 2 )) ” 
  &&  “ (i >= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  (((out + ((total + 4 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_missing_i out (total + 4 ) (i + 2 ) (total + 5 ) )
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
|--
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 4 ) )
  **  (CharArray.seg out (total + 4 ) (total + 5 ) (cons (0) (nil)) )
.

Definition p079_decimal_to_binary_entail_wit_8 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (0 <= (total + 2 )) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (((out + ((total + 3 ) * sizeof(CHAR) ) )) # Char  |-> 98)
  **  (CharArray.undef_missing_i out (total + 3 ) (total + 2 ) (total + 4 ) )
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.seg out (total + 4 ) (total + 5 ) (cons (0) (nil)) )
|--
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 3 ) )
  **  (CharArray.seg out (total + 3 ) (total + 5 ) (cons (98) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_entail_wit_9 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (0 <= (total + 2 )) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.full out ((total + 2 ) + 1 ) (app ((app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total))))) ((cons (100) (nil)))) )
  **  (CharArray.undef_seg out ((total + 2 ) + 1 ) (total + 3 ) )
  **  (CharArray.seg out (total + 3 ) (total + 5 ) (cons (98) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre decimal_pre bits out_l ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_entail_wit_10 := 
forall (decimal_pre: Z) (out_l_2: (@list Z)) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre decimal_pre bits out_l_2 ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ ((total + 5 ) = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= decimal_pre) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((decimal_pre > 0) -> (1 <= bits)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre decimal_pre bits out_l ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_entail_wit_11 := 
forall (decimal_pre: Z) (out: Z) (out_l_2: (@list Z)) (bits: Z) (num: Z) (total: Z) (i: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (1 <= bits)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num bits out_l_2 ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= (bits - 1 )) ” 
  &&  “ ((bits - 1 ) < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num ((bits - 1 ) + 1 ) out_l ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_entail_wit_12 := 
forall (decimal_pre: Z) (out_l_2: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (0 <= (total + 5 )) ” 
  &&  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l_2 ) ”
  &&  (CharArray.full out (total + 5 ) (replace_Znth ((bits + 2 )) ((48 + (num % ( 2 ) ) )) ((app (out_l_2) ((cons (0) (nil)))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre (num ÷ 2 ) bits out_l ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_entail_wit_13 := 
forall (decimal_pre: Z) (out_l_2: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre (num ÷ 2 ) bits out_l_2 ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ (((num ÷ 2 ) > 0) -> (1 <= bits)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre (num ÷ 2 ) bits out_l ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_entail_wit_14 := 
forall (decimal_pre: Z) (out: Z) (out_l_2: (@list Z)) (bits: Z) (num: Z) (total: Z) (i: Z) (x: Z) ,
  “ (num <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (1 <= bits)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num bits out_l_2 ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (1 <= (total + 4 )) ” 
  &&  “ ((total + 4 ) < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = (total + 4 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (total + 4 ))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_79_spec decimal_pre out_l ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_return_wit_1 := 
forall (decimal_pre: Z) (out_l_2: (@list Z)) (x: Z) (num: Z) (bits: Z) (i: Z) (total: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (1 <= (total + 4 )) ” 
  &&  “ ((total + 4 ) < INT_MAX) ” 
  &&  “ ((Zlength (out_l_2)) = (total + 4 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (total + 4 ))) -> ((Znth (k_2) (out_l_2) (0)) <> 0)) ” 
  &&  “ (problem_79_spec decimal_pre out_l_2 ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_79_spec decimal_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_return_wit_2 := 
forall (decimal_pre: Z) (out_zero: Z) ,
  “ (decimal_pre = 0) ” 
  &&  “ (problem_79_spec decimal_pre (cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil)))))))))) ) ” 
  &&  “ ((Zlength ((cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil)))))))))))) = 5) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 5)) -> ((Znth (k_2) ((cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil))))))))))) (0)) <> 0)) ”
  &&  (CharArray.full out_zero 6 (app ((cons (100) ((cons (98) ((cons (48) ((cons (100) ((cons (98) (nil))))))))))) ((cons (0) (nil)))) )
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

Definition p079_decimal_to_binary_partial_solve_wit_8_pure := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  ((( &( "decimal" ) )) # Int  |-> decimal_pre)
  **  ((( &( "orig" ) )) # Int  |-> decimal_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> decimal_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((total + 5 ) > 0) ”
.

Definition p079_decimal_to_binary_partial_solve_wit_8_aux := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  emp
|--
  “ ((total + 5 ) > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  emp
.

Definition p079_decimal_to_binary_partial_solve_wit_8 := p079_decimal_to_binary_partial_solve_wit_8_pure -> p079_decimal_to_binary_partial_solve_wit_8_aux.

Definition p079_decimal_to_binary_partial_solve_wit_9 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.undef_full retval (total + 5 ) )
|--
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 (total + 5 ) )
.

Definition p079_decimal_to_binary_partial_solve_wit_10 := 
forall (decimal_pre: Z) (x: Z) (total: Z) (bits: Z) (i: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) (total + 5 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
|--
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) (total + 5 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 100)
.

Definition p079_decimal_to_binary_partial_solve_wit_11 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (i < total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
  **  (CharArray.undef_seg out (i + 2 ) (total + 5 ) )
|--
  “ (0 <= (i + 2 )) ” 
  &&  “ (i < total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  (((out + ((i + 2 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (i + 2 ) (i + 2 ) (total + 5 ) )
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
.

Definition p079_decimal_to_binary_partial_solve_wit_12 := 
forall (decimal_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (x: Z) ,
  “ (i >= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
  **  (CharArray.undef_seg out (i + 2 ) (total + 5 ) )
|--
  “ (0 <= (i + 2 )) ” 
  &&  “ (i >= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= total) ”
  &&  (((out + ((total + 4 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (total + 4 ) (i + 2 ) (total + 5 ) )
  **  (CharArray.full out (i + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (i)))) )
.

Definition p079_decimal_to_binary_partial_solve_wit_13 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 4 ) )
  **  (CharArray.seg out (total + 4 ) (total + 5 ) (cons (0) (nil)) )
|--
  “ (0 <= (total + 2 )) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (((out + ((total + 3 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (total + 3 ) (total + 2 ) (total + 4 ) )
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.seg out (total + 4 ) (total + 5 ) (cons (0) (nil)) )
.

Definition p079_decimal_to_binary_partial_solve_wit_14 := 
forall (decimal_pre: Z) (x: Z) (bits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.undef_seg out (total + 2 ) (total + 3 ) )
  **  (CharArray.seg out (total + 3 ) (total + 5 ) (cons (98) ((cons (0) (nil)))) )
|--
  “ (0 <= (total + 2 )) ” 
  &&  “ (x = 0) ” 
  &&  “ (bits = total) ” 
  &&  “ (i = total) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ”
  &&  (((out + ((total + 2 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (total + 2 ) (total + 2 ) (total + 3 ) )
  **  (CharArray.full out (total + 2 ) (app ((cons (100) ((cons (98) (nil))))) ((repeat_Z (0) (total)))) )
  **  (CharArray.seg out (total + 3 ) (total + 5 ) (cons (98) ((cons (0) (nil)))) )
.

Definition p079_decimal_to_binary_partial_solve_wit_15 := 
forall (decimal_pre: Z) (out_l: (@list Z)) (x: Z) (i: Z) (total: Z) (num: Z) (bits: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l ) ”
  &&  (CharArray.full out (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= (total + 5 )) ” 
  &&  “ (x = 0) ” 
  &&  “ (i = (total + 5 )) ” 
  &&  “ (0 < decimal_pre) ” 
  &&  “ ((decimal_pre + 5 ) < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) <= 1) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= decimal_pre) ” 
  &&  “ ((total + 5 ) < INT_MAX) ” 
  &&  “ (binary_count_state decimal_pre 0 total ) ” 
  &&  “ (decimal_binary_full_state decimal_pre num (bits + 1 ) out_l ) ”
  &&  (((out + ((bits + 2 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out (bits + 2 ) 0 (total + 5 ) (app (out_l) ((cons (0) (nil)))) )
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
Axiom proof_of_p079_decimal_to_binary_safety_wit_25 : p079_decimal_to_binary_safety_wit_25.
Axiom proof_of_p079_decimal_to_binary_safety_wit_26 : p079_decimal_to_binary_safety_wit_26.
Axiom proof_of_p079_decimal_to_binary_safety_wit_27 : p079_decimal_to_binary_safety_wit_27.
Axiom proof_of_p079_decimal_to_binary_safety_wit_28 : p079_decimal_to_binary_safety_wit_28.
Axiom proof_of_p079_decimal_to_binary_safety_wit_29 : p079_decimal_to_binary_safety_wit_29.
Axiom proof_of_p079_decimal_to_binary_safety_wit_30 : p079_decimal_to_binary_safety_wit_30.
Axiom proof_of_p079_decimal_to_binary_safety_wit_31 : p079_decimal_to_binary_safety_wit_31.
Axiom proof_of_p079_decimal_to_binary_safety_wit_32 : p079_decimal_to_binary_safety_wit_32.
Axiom proof_of_p079_decimal_to_binary_safety_wit_33 : p079_decimal_to_binary_safety_wit_33.
Axiom proof_of_p079_decimal_to_binary_safety_wit_34 : p079_decimal_to_binary_safety_wit_34.
Axiom proof_of_p079_decimal_to_binary_safety_wit_35 : p079_decimal_to_binary_safety_wit_35.
Axiom proof_of_p079_decimal_to_binary_safety_wit_36 : p079_decimal_to_binary_safety_wit_36.
Axiom proof_of_p079_decimal_to_binary_safety_wit_37 : p079_decimal_to_binary_safety_wit_37.
Axiom proof_of_p079_decimal_to_binary_safety_wit_38 : p079_decimal_to_binary_safety_wit_38.
Axiom proof_of_p079_decimal_to_binary_safety_wit_39 : p079_decimal_to_binary_safety_wit_39.
Axiom proof_of_p079_decimal_to_binary_safety_wit_40 : p079_decimal_to_binary_safety_wit_40.
Axiom proof_of_p079_decimal_to_binary_safety_wit_41 : p079_decimal_to_binary_safety_wit_41.
Axiom proof_of_p079_decimal_to_binary_safety_wit_42 : p079_decimal_to_binary_safety_wit_42.
Axiom proof_of_p079_decimal_to_binary_safety_wit_43 : p079_decimal_to_binary_safety_wit_43.
Axiom proof_of_p079_decimal_to_binary_safety_wit_44 : p079_decimal_to_binary_safety_wit_44.
Axiom proof_of_p079_decimal_to_binary_safety_wit_45 : p079_decimal_to_binary_safety_wit_45.
Axiom proof_of_p079_decimal_to_binary_safety_wit_46 : p079_decimal_to_binary_safety_wit_46.
Axiom proof_of_p079_decimal_to_binary_safety_wit_47 : p079_decimal_to_binary_safety_wit_47.
Axiom proof_of_p079_decimal_to_binary_safety_wit_48 : p079_decimal_to_binary_safety_wit_48.
Axiom proof_of_p079_decimal_to_binary_safety_wit_49 : p079_decimal_to_binary_safety_wit_49.
Axiom proof_of_p079_decimal_to_binary_safety_wit_50 : p079_decimal_to_binary_safety_wit_50.
Axiom proof_of_p079_decimal_to_binary_safety_wit_51 : p079_decimal_to_binary_safety_wit_51.
Axiom proof_of_p079_decimal_to_binary_safety_wit_52 : p079_decimal_to_binary_safety_wit_52.
Axiom proof_of_p079_decimal_to_binary_safety_wit_53 : p079_decimal_to_binary_safety_wit_53.
Axiom proof_of_p079_decimal_to_binary_safety_wit_54 : p079_decimal_to_binary_safety_wit_54.
Axiom proof_of_p079_decimal_to_binary_safety_wit_55 : p079_decimal_to_binary_safety_wit_55.
Axiom proof_of_p079_decimal_to_binary_safety_wit_56 : p079_decimal_to_binary_safety_wit_56.
Axiom proof_of_p079_decimal_to_binary_safety_wit_57 : p079_decimal_to_binary_safety_wit_57.
Axiom proof_of_p079_decimal_to_binary_entail_wit_1 : p079_decimal_to_binary_entail_wit_1.
Axiom proof_of_p079_decimal_to_binary_entail_wit_2 : p079_decimal_to_binary_entail_wit_2.
Axiom proof_of_p079_decimal_to_binary_entail_wit_3 : p079_decimal_to_binary_entail_wit_3.
Axiom proof_of_p079_decimal_to_binary_entail_wit_4 : p079_decimal_to_binary_entail_wit_4.
Axiom proof_of_p079_decimal_to_binary_entail_wit_5 : p079_decimal_to_binary_entail_wit_5.
Axiom proof_of_p079_decimal_to_binary_entail_wit_6 : p079_decimal_to_binary_entail_wit_6.
Axiom proof_of_p079_decimal_to_binary_entail_wit_7 : p079_decimal_to_binary_entail_wit_7.
Axiom proof_of_p079_decimal_to_binary_entail_wit_8 : p079_decimal_to_binary_entail_wit_8.
Axiom proof_of_p079_decimal_to_binary_entail_wit_9 : p079_decimal_to_binary_entail_wit_9.
Axiom proof_of_p079_decimal_to_binary_entail_wit_10 : p079_decimal_to_binary_entail_wit_10.
Axiom proof_of_p079_decimal_to_binary_entail_wit_11 : p079_decimal_to_binary_entail_wit_11.
Axiom proof_of_p079_decimal_to_binary_entail_wit_12 : p079_decimal_to_binary_entail_wit_12.
Axiom proof_of_p079_decimal_to_binary_entail_wit_13 : p079_decimal_to_binary_entail_wit_13.
Axiom proof_of_p079_decimal_to_binary_entail_wit_14 : p079_decimal_to_binary_entail_wit_14.
Axiom proof_of_p079_decimal_to_binary_return_wit_1 : p079_decimal_to_binary_return_wit_1.
Axiom proof_of_p079_decimal_to_binary_return_wit_2 : p079_decimal_to_binary_return_wit_2.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_1_pure : p079_decimal_to_binary_partial_solve_wit_1_pure.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_1 : p079_decimal_to_binary_partial_solve_wit_1.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_2 : p079_decimal_to_binary_partial_solve_wit_2.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_3 : p079_decimal_to_binary_partial_solve_wit_3.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_4 : p079_decimal_to_binary_partial_solve_wit_4.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_5 : p079_decimal_to_binary_partial_solve_wit_5.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_6 : p079_decimal_to_binary_partial_solve_wit_6.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_7 : p079_decimal_to_binary_partial_solve_wit_7.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_8_pure : p079_decimal_to_binary_partial_solve_wit_8_pure.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_8 : p079_decimal_to_binary_partial_solve_wit_8.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_9 : p079_decimal_to_binary_partial_solve_wit_9.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_10 : p079_decimal_to_binary_partial_solve_wit_10.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_11 : p079_decimal_to_binary_partial_solve_wit_11.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_12 : p079_decimal_to_binary_partial_solve_wit_12.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_13 : p079_decimal_to_binary_partial_solve_wit_13.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_14 : p079_decimal_to_binary_partial_solve_wit_14.
Axiom proof_of_p079_decimal_to_binary_partial_solve_wit_15 : p079_decimal_to_binary_partial_solve_wit_15.

End VC_Correct.
