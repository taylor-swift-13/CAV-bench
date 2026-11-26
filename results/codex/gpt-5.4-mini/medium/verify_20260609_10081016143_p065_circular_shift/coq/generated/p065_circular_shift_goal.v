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
Require Import p065_circular_shift.
Require Import base_conversion_lib.
Require Import p065_circular_shift.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p065_circular_shift -----*)

Definition p065_circular_shift_safety_wit_1 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "buf" ) )) # Ptr  |->_)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (64 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 64) ”
.

Definition p065_circular_shift_safety_wit_2 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  (CharArray.undef_full retval 64 )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_3 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "tmp" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval 64 )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_4 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval 64 )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_5 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval 64 )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_6 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval 64 )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_7 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval 64 )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_8 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval 64 )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p065_circular_shift_safety_wit_9 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_10 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_11 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 64 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_12 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_13 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition p065_circular_shift_safety_wit_14 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_15 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> (n + 1 ))
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_16 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> (n + 1 ))
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_17 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (buf: Z) (tmp: Z) (n: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_18 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i <= n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg buf i 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_19 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i <= n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.full buf (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (i + 1 ) 64 )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_20 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_21 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ ((fill - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (fill - 1 )) ”
.

Definition p065_circular_shift_safety_wit_22 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_23 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ ((48 + (tmp % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (tmp % ( 10 ) ) )) ”
.

Definition p065_circular_shift_safety_wit_24 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_25 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p065_circular_shift_safety_wit_26 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_27 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (replace_Znth ((fill - 1 )) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app (buf_l) ((cons (0) (nil)))))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_28 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (replace_Znth ((fill - 1 )) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app (buf_l) ((cons (0) (nil)))))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_29 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (tmp: Z) (fill: Z) (n: Z) (buf: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ ((n + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition p065_circular_shift_safety_wit_30 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (tmp: Z) (fill: Z) (n: Z) (buf: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_31 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_seg retval (1 + 1 ) 64 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 1)
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ ((1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 + 1 )) ”
.

Definition p065_circular_shift_safety_wit_32 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_seg retval (1 + 1 ) 64 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 1)
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_33 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (out: Z) (n: Z) ,
  “ (n < shift_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_34 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (out: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ False ”
.

Definition p065_circular_shift_safety_wit_35 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (((n - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - 1 ) - i )) ”
.

Definition p065_circular_shift_safety_wit_36 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition p065_circular_shift_safety_wit_37 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_38 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((Znth ((n - 1 ) - i ) (app (buf_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_39 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (out: Z) (n: Z) ,
  “ (n >= shift_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_40 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (out: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ False ”
.

Definition p065_circular_shift_safety_wit_41 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (out: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "src" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (((n - shift_pre ) + i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - shift_pre ) + i )) ”
.

Definition p065_circular_shift_safety_wit_42 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (out: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "src" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((n - shift_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - shift_pre )) ”
.

Definition p065_circular_shift_safety_wit_43 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (out: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (n: Z) (i: Z) ,
  “ (((n - shift_pre ) + i ) >= n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "src" ) )) # Int  |-> ((n - shift_pre ) + i ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((((n - shift_pre ) + i ) - n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((n - shift_pre ) + i ) - n )) ”
.

Definition p065_circular_shift_safety_wit_44 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) (src: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((Znth src (app (buf_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_entail_wit_1 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval 64 )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 = 0) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.undef_full retval 64 )
.

Definition p065_circular_shift_entail_wit_2 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (buf: Z) ,
  “ (i = 0) ” 
  &&  “ (buf <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
|--
  EX (n: Z)  (tmp: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> n)
.

Definition p065_circular_shift_entail_wit_3 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  emp
|--
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= (tmp ÷ 10 )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (base_count_state x_pre 10 (tmp ÷ 10 ) (n + 1 ) ) ”
  &&  emp
.

Definition p065_circular_shift_entail_wit_4 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) ,
  “ (tmp <= 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  emp
|--
  EX (buf: Z)  (i: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
.

Definition p065_circular_shift_entail_wit_5 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (buf: Z) (tmp: Z) (n: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  (CharArray.undef_full buf 64 )
|--
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.full buf 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg buf 0 64 )
.

Definition p065_circular_shift_entail_wit_6 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i <= n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.full buf (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (i + 1 ) 64 )
|--
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.full buf (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg buf (i + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_7 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i > n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.full buf i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg buf i 64 )
|--
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.undef_full buf 64 )
  **  (CharArray.full buf (n + 1 ) (repeat_Z (0) ((n + 1 ))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_8 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (buf: Z) (tmp: Z) (n: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.undef_full buf 64 )
  **  (CharArray.full buf (n + 1 ) (repeat_Z (0) ((n + 1 ))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  EX (fill: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (x_pre = x_pre) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  ((( &( "fill" ) )) # Int  |-> fill)
  **  (CharArray.full buf (n + 1 ) (repeat_Z (0) ((n + 1 ))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_9 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (buf: Z) (tmp: Z) (fill: Z) (n: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (tmp = x_pre) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.full buf (n + 1 ) (repeat_Z (0) ((n + 1 ))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (tmp = x_pre) ” 
  &&  “ (n = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((tmp > 0) -> (0 < n)) ” 
  &&  “ ((tmp = 0) -> (n = 0)) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.full buf (n + 1 ) (repeat_Z (0) ((n + 1 ))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_10 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (buf: Z) (tmp: Z) (fill: Z) (n: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (tmp = x_pre) ” 
  &&  “ (fill = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full buf (n + 1 ) (repeat_Z (0) ((n + 1 ))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  EX (buf_l: (@list Z)) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
.

Definition p065_circular_shift_entail_wit_11 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l_2: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l_2 ) ”
  &&  (CharArray.full buf (n + 1 ) (replace_Znth ((fill - 1 )) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app (buf_l_2) ((cons (0) (nil)))))) )
|--
  EX (buf_l: (@list Z)) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= (tmp ÷ 10 )) ” 
  &&  “ (0 <= (fill - 1 )) ” 
  &&  “ ((fill - 1 ) <= n) ” 
  &&  “ (((tmp ÷ 10 ) > 0) -> (0 < (fill - 1 ))) ” 
  &&  “ (((tmp ÷ 10 ) = 0) -> ((fill - 1 ) = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 (tmp ÷ 10 ) (fill - 1 ) buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
.

Definition p065_circular_shift_entail_wit_12 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l_2: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (tmp <= 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l_2 ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l_2) ((cons (0) (nil)))) )
|--
  EX (buf_l: (@list Z)) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
.

Definition p065_circular_shift_entail_wit_13_1 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (tmp: Z) (fill: Z) (n: Z) (buf: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (CharArray.undef_full retval (n + 1 ) )
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  EX (i: Z) ,
  “ (i = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full retval (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_13_2 := 
forall (shift_pre: Z) (x_pre: Z) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_full retval (1 + 1 ) )
  **  (CharArray.undef_seg retval_2 (1 + 1 ) 64 )
  **  (((retval_2 + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval_2 + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "buf" ) )) # Ptr  |-> retval_2)
|--
  “ (0 = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < 1) ”
  &&  (CharArray.undef_full retval (1 + 1 ) )
.

Definition p065_circular_shift_entail_wit_14 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (out: Z) (n: Z) ,
  “ (n < shift_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ”
  &&  (CharArray.undef_full out (n + 1 ) )
|--
  EX (buf: Z)  (out_l: (@list Z))  (buf_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre 0 out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_15 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (out: Z) (out_l_2: (@list Z)) (buf_l_2: (@list Z)) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l_2)) = n) ” 
  &&  “ ((Zlength (out_l_2)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l_2 ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  (CharArray.undef_full out (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l_2) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l_2 )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (out_l: (@list Z))  (buf_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_16 := 
forall (shift_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (buf_l_2: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l_2)) = n) ” 
  &&  “ ((Zlength (out_l_2)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l_2 ) ”
  &&  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((Znth ((n - 1 ) - i ) (app (buf_l_2) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (buf_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre (i + 1 ) out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  (CharArray.undef_full out (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_17 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (out: Z) (n: Z) ,
  “ (n >= shift_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ”
  &&  (CharArray.undef_full out (n + 1 ) )
|--
  EX (buf: Z)  (out_l: (@list Z))  (buf_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre 0 out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.undef_full out (n + 1 ) )
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_18_1 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (out: Z) (out_l_2: (@list Z)) (buf_l_2: (@list Z)) (n: Z) (i: Z) ,
  “ (((n - shift_pre ) + i ) >= n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l_2)) = n) ” 
  &&  “ ((Zlength (out_l_2)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l_2 ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  (CharArray.undef_full out (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l_2) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l_2 )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (out_l: (@list Z))  (buf_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (((n - shift_pre ) + i ) - n )) ” 
  &&  “ ((((n - shift_pre ) + i ) - n ) < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_18_2 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (out: Z) (out_l_2: (@list Z)) (buf_l_2: (@list Z)) (n: Z) (i: Z) ,
  “ (((n - shift_pre ) + i ) < n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l_2)) = n) ” 
  &&  “ ((Zlength (out_l_2)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l_2 ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  (CharArray.undef_full out (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l_2) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l_2 )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (out_l: (@list Z))  (buf_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= ((n - shift_pre ) + i )) ” 
  &&  “ (((n - shift_pre ) + i ) < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_19 := 
forall (shift_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (buf_l_2: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) (src: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l_2)) = n) ” 
  &&  “ ((Zlength (out_l_2)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l_2 ) ”
  &&  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((Znth src (app (buf_l_2) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (buf_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre (i + 1 ) out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  (CharArray.undef_full out (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
.

Definition p065_circular_shift_partial_solve_wit_1_pure := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "buf" ) )) # Ptr  |->_)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (64 > 0) ”
.

Definition p065_circular_shift_partial_solve_wit_1_aux := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  emp
|--
  “ (64 > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  emp
.

Definition p065_circular_shift_partial_solve_wit_1 := p065_circular_shift_partial_solve_wit_1_pure -> p065_circular_shift_partial_solve_wit_1_aux.

Definition p065_circular_shift_partial_solve_wit_2 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_full retval 64 )
|--
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 64 )
.

Definition p065_circular_shift_partial_solve_wit_3 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
.

Definition p065_circular_shift_partial_solve_wit_4 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i <= n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (CharArray.full buf i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg buf i 64 )
|--
  “ (i <= n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < 64) ”
  &&  (((buf + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i buf i i 64 )
  **  (CharArray.full buf i (repeat_Z (0) (i)) )
.

Definition p065_circular_shift_partial_solve_wit_5 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (n: Z) (fill: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (tmp > 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ ((tmp > 0) -> (0 < fill)) ” 
  &&  “ ((tmp = 0) -> (fill = 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (((buf + ((fill - 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i buf (fill - 1 ) 0 (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
.

Definition p065_circular_shift_partial_solve_wit_6_pure := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (tmp: Z) (fill: Z) (n: Z) (buf: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ ((n + 1 ) > 0) ”
.

Definition p065_circular_shift_partial_solve_wit_6_aux := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (tmp: Z) (fill: Z) (n: Z) (buf: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
|--
  “ ((n + 1 ) > 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
.

Definition p065_circular_shift_partial_solve_wit_6 := p065_circular_shift_partial_solve_wit_6_pure -> p065_circular_shift_partial_solve_wit_6_aux.

Definition p065_circular_shift_partial_solve_wit_7_pure := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_seg retval (1 + 1 ) 64 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 1)
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ ((1 + 1 ) > 0) ”
.

Definition p065_circular_shift_partial_solve_wit_7_aux := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 64 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ ((1 + 1 ) > 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 64 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
.

Definition p065_circular_shift_partial_solve_wit_7 := p065_circular_shift_partial_solve_wit_7_pure -> p065_circular_shift_partial_solve_wit_7_aux.

Definition p065_circular_shift_partial_solve_wit_8 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (((buf + (((n - 1 ) - i ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((n - 1 ) - i ) (app (buf_l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i buf ((n - 1 ) - i ) 0 (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_partial_solve_wit_9 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
.

Definition p065_circular_shift_partial_solve_wit_10 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) (src: Z) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (((buf + (src * sizeof(CHAR) ) )) # Char  |-> (Znth src (app (buf_l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i buf src 0 (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_partial_solve_wit_11 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (buf_l: (@list Z)) (out: Z) (buf: Z) (i: Z) (n: Z) (src: Z) ,
  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (buf <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (0 < n) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ” 
  &&  “ (base_fill_full_state x_pre 10 0 0 buf_l ) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p065_circular_shift_safety_wit_1 : p065_circular_shift_safety_wit_1.
Axiom proof_of_p065_circular_shift_safety_wit_2 : p065_circular_shift_safety_wit_2.
Axiom proof_of_p065_circular_shift_safety_wit_3 : p065_circular_shift_safety_wit_3.
Axiom proof_of_p065_circular_shift_safety_wit_4 : p065_circular_shift_safety_wit_4.
Axiom proof_of_p065_circular_shift_safety_wit_5 : p065_circular_shift_safety_wit_5.
Axiom proof_of_p065_circular_shift_safety_wit_6 : p065_circular_shift_safety_wit_6.
Axiom proof_of_p065_circular_shift_safety_wit_7 : p065_circular_shift_safety_wit_7.
Axiom proof_of_p065_circular_shift_safety_wit_8 : p065_circular_shift_safety_wit_8.
Axiom proof_of_p065_circular_shift_safety_wit_9 : p065_circular_shift_safety_wit_9.
Axiom proof_of_p065_circular_shift_safety_wit_10 : p065_circular_shift_safety_wit_10.
Axiom proof_of_p065_circular_shift_safety_wit_11 : p065_circular_shift_safety_wit_11.
Axiom proof_of_p065_circular_shift_safety_wit_12 : p065_circular_shift_safety_wit_12.
Axiom proof_of_p065_circular_shift_safety_wit_13 : p065_circular_shift_safety_wit_13.
Axiom proof_of_p065_circular_shift_safety_wit_14 : p065_circular_shift_safety_wit_14.
Axiom proof_of_p065_circular_shift_safety_wit_15 : p065_circular_shift_safety_wit_15.
Axiom proof_of_p065_circular_shift_safety_wit_16 : p065_circular_shift_safety_wit_16.
Axiom proof_of_p065_circular_shift_safety_wit_17 : p065_circular_shift_safety_wit_17.
Axiom proof_of_p065_circular_shift_safety_wit_18 : p065_circular_shift_safety_wit_18.
Axiom proof_of_p065_circular_shift_safety_wit_19 : p065_circular_shift_safety_wit_19.
Axiom proof_of_p065_circular_shift_safety_wit_20 : p065_circular_shift_safety_wit_20.
Axiom proof_of_p065_circular_shift_safety_wit_21 : p065_circular_shift_safety_wit_21.
Axiom proof_of_p065_circular_shift_safety_wit_22 : p065_circular_shift_safety_wit_22.
Axiom proof_of_p065_circular_shift_safety_wit_23 : p065_circular_shift_safety_wit_23.
Axiom proof_of_p065_circular_shift_safety_wit_24 : p065_circular_shift_safety_wit_24.
Axiom proof_of_p065_circular_shift_safety_wit_25 : p065_circular_shift_safety_wit_25.
Axiom proof_of_p065_circular_shift_safety_wit_26 : p065_circular_shift_safety_wit_26.
Axiom proof_of_p065_circular_shift_safety_wit_27 : p065_circular_shift_safety_wit_27.
Axiom proof_of_p065_circular_shift_safety_wit_28 : p065_circular_shift_safety_wit_28.
Axiom proof_of_p065_circular_shift_safety_wit_29 : p065_circular_shift_safety_wit_29.
Axiom proof_of_p065_circular_shift_safety_wit_30 : p065_circular_shift_safety_wit_30.
Axiom proof_of_p065_circular_shift_safety_wit_31 : p065_circular_shift_safety_wit_31.
Axiom proof_of_p065_circular_shift_safety_wit_32 : p065_circular_shift_safety_wit_32.
Axiom proof_of_p065_circular_shift_safety_wit_33 : p065_circular_shift_safety_wit_33.
Axiom proof_of_p065_circular_shift_safety_wit_34 : p065_circular_shift_safety_wit_34.
Axiom proof_of_p065_circular_shift_safety_wit_35 : p065_circular_shift_safety_wit_35.
Axiom proof_of_p065_circular_shift_safety_wit_36 : p065_circular_shift_safety_wit_36.
Axiom proof_of_p065_circular_shift_safety_wit_37 : p065_circular_shift_safety_wit_37.
Axiom proof_of_p065_circular_shift_safety_wit_38 : p065_circular_shift_safety_wit_38.
Axiom proof_of_p065_circular_shift_safety_wit_39 : p065_circular_shift_safety_wit_39.
Axiom proof_of_p065_circular_shift_safety_wit_40 : p065_circular_shift_safety_wit_40.
Axiom proof_of_p065_circular_shift_safety_wit_41 : p065_circular_shift_safety_wit_41.
Axiom proof_of_p065_circular_shift_safety_wit_42 : p065_circular_shift_safety_wit_42.
Axiom proof_of_p065_circular_shift_safety_wit_43 : p065_circular_shift_safety_wit_43.
Axiom proof_of_p065_circular_shift_safety_wit_44 : p065_circular_shift_safety_wit_44.
Axiom proof_of_p065_circular_shift_entail_wit_1 : p065_circular_shift_entail_wit_1.
Axiom proof_of_p065_circular_shift_entail_wit_2 : p065_circular_shift_entail_wit_2.
Axiom proof_of_p065_circular_shift_entail_wit_3 : p065_circular_shift_entail_wit_3.
Axiom proof_of_p065_circular_shift_entail_wit_4 : p065_circular_shift_entail_wit_4.
Axiom proof_of_p065_circular_shift_entail_wit_5 : p065_circular_shift_entail_wit_5.
Axiom proof_of_p065_circular_shift_entail_wit_6 : p065_circular_shift_entail_wit_6.
Axiom proof_of_p065_circular_shift_entail_wit_7 : p065_circular_shift_entail_wit_7.
Axiom proof_of_p065_circular_shift_entail_wit_8 : p065_circular_shift_entail_wit_8.
Axiom proof_of_p065_circular_shift_entail_wit_9 : p065_circular_shift_entail_wit_9.
Axiom proof_of_p065_circular_shift_entail_wit_10 : p065_circular_shift_entail_wit_10.
Axiom proof_of_p065_circular_shift_entail_wit_11 : p065_circular_shift_entail_wit_11.
Axiom proof_of_p065_circular_shift_entail_wit_12 : p065_circular_shift_entail_wit_12.
Axiom proof_of_p065_circular_shift_entail_wit_13_1 : p065_circular_shift_entail_wit_13_1.
Axiom proof_of_p065_circular_shift_entail_wit_13_2 : p065_circular_shift_entail_wit_13_2.
Axiom proof_of_p065_circular_shift_entail_wit_14 : p065_circular_shift_entail_wit_14.
Axiom proof_of_p065_circular_shift_entail_wit_15 : p065_circular_shift_entail_wit_15.
Axiom proof_of_p065_circular_shift_entail_wit_16 : p065_circular_shift_entail_wit_16.
Axiom proof_of_p065_circular_shift_entail_wit_17 : p065_circular_shift_entail_wit_17.
Axiom proof_of_p065_circular_shift_entail_wit_18_1 : p065_circular_shift_entail_wit_18_1.
Axiom proof_of_p065_circular_shift_entail_wit_18_2 : p065_circular_shift_entail_wit_18_2.
Axiom proof_of_p065_circular_shift_entail_wit_19 : p065_circular_shift_entail_wit_19.
Axiom proof_of_p065_circular_shift_partial_solve_wit_1_pure : p065_circular_shift_partial_solve_wit_1_pure.
Axiom proof_of_p065_circular_shift_partial_solve_wit_1 : p065_circular_shift_partial_solve_wit_1.
Axiom proof_of_p065_circular_shift_partial_solve_wit_2 : p065_circular_shift_partial_solve_wit_2.
Axiom proof_of_p065_circular_shift_partial_solve_wit_3 : p065_circular_shift_partial_solve_wit_3.
Axiom proof_of_p065_circular_shift_partial_solve_wit_4 : p065_circular_shift_partial_solve_wit_4.
Axiom proof_of_p065_circular_shift_partial_solve_wit_5 : p065_circular_shift_partial_solve_wit_5.
Axiom proof_of_p065_circular_shift_partial_solve_wit_6_pure : p065_circular_shift_partial_solve_wit_6_pure.
Axiom proof_of_p065_circular_shift_partial_solve_wit_6 : p065_circular_shift_partial_solve_wit_6.
Axiom proof_of_p065_circular_shift_partial_solve_wit_7_pure : p065_circular_shift_partial_solve_wit_7_pure.
Axiom proof_of_p065_circular_shift_partial_solve_wit_7 : p065_circular_shift_partial_solve_wit_7.
Axiom proof_of_p065_circular_shift_partial_solve_wit_8 : p065_circular_shift_partial_solve_wit_8.
Axiom proof_of_p065_circular_shift_partial_solve_wit_9 : p065_circular_shift_partial_solve_wit_9.
Axiom proof_of_p065_circular_shift_partial_solve_wit_10 : p065_circular_shift_partial_solve_wit_10.
Axiom proof_of_p065_circular_shift_partial_solve_wit_11 : p065_circular_shift_partial_solve_wit_11.

End VC_Correct.
