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
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (i: Z) (n: Z) (tmp: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_13 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (i: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
|--
  “ ((n + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition p065_circular_shift_safety_wit_14 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (i: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_15 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (i: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_16 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (i: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "n" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_17 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (i: Z) (fill: Z) (buf: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_full buf 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_18 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i <= n) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg buf i 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_19 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i <= n) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (i + 1 ) 64 )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_20 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (i: Z) (fill: Z) (tmp: Z) (n: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) (fill))) ((sublist (fill) (n) ((decimal_digits (x_pre))))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_21 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (i: Z) (fill: Z) (tmp: Z) (n: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) (fill))) ((sublist (fill) (n) ((decimal_digits (x_pre))))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((fill - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (fill - 1 )) ”
.

Definition p065_circular_shift_safety_wit_22 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (i: Z) (fill: Z) (tmp: Z) (n: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) (fill))) ((sublist (fill) (n) ((decimal_digits (x_pre))))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_23 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((48 + (tmp % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (tmp % ( 10 ) ) )) ”
.

Definition p065_circular_shift_safety_wit_24 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_25 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p065_circular_shift_safety_wit_26 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_27 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (replace_Znth (fill) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app (buf_l) ((cons (0) (nil)))))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_28 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (replace_Znth (fill) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app (buf_l) ((cons (0) (nil)))))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_29 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((n + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition p065_circular_shift_safety_wit_30 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_31 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (i: Z) (fill: Z) (buf: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((n + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition p065_circular_shift_safety_wit_32 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (i: Z) (fill: Z) (buf: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_33 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) (buf: Z) ,
  “ (n < shift_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_34 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (((n - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - 1 ) - i )) ”
.

Definition p065_circular_shift_safety_wit_35 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition p065_circular_shift_safety_wit_36 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_37 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((Znth ((n - 1 ) - i ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_38 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) (buf: Z) ,
  “ (n >= shift_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_39 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  ((( &( "src" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (((n - shift_pre ) + i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - shift_pre ) + i )) ”
.

Definition p065_circular_shift_safety_wit_40 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  ((( &( "src" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((n - shift_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - shift_pre )) ”
.

Definition p065_circular_shift_safety_wit_41 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (((n - shift_pre ) + i ) >= n) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  ((( &( "src" ) )) # Int  |-> ((n - shift_pre ) + i ))
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((((n - shift_pre ) + i ) - n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((n - shift_pre ) + i ) - n )) ”
.

Definition p065_circular_shift_safety_wit_42 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (src: Z) (buf: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (src = (circular_shift_index (n) (shift_pre) (i))) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((Znth src (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_43 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (buf: Z) (out: Z) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength (out_l))) ” 
  &&  “ (out_l = (circular_shift_output (x_pre) (shift_pre))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (i = n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out n out_l )
  **  (CharArray.undef_seg out n (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_entail_wit_1 := 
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
  “ (x_pre = 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (1 = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (CharArray.full retval (1 + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg retval (1 + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_2 := 
forall (shift_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (problem_65_pre x_pre shift_pre ) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ”
  &&  (CharArray.undef_full retval 64 )
|--
  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (base_count_state x_pre 10 x_pre 0 ) ”
  &&  (CharArray.undef_full retval 64 )
.

Definition p065_circular_shift_entail_wit_3 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (i: Z) (n: Z) (tmp: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  (CharArray.undef_full buf 64 )
|--
  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= (tmp ÷ 10 )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state x_pre 10 (tmp ÷ 10 ) (n + 1 ) ) ”
  &&  (CharArray.undef_full buf 64 )
.

Definition p065_circular_shift_entail_wit_4 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (i: Z) (n: Z) (tmp: Z) ,
  “ (tmp <= 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= n) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state x_pre 10 tmp n ) ”
  &&  (CharArray.undef_full buf 64 )
|--
  “ (0 < x_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.undef_full buf 64 )
.

Definition p065_circular_shift_entail_wit_5 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (i: Z) (fill: Z) (buf: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.undef_full buf 64 )
|--
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg buf 0 64 )
.

Definition p065_circular_shift_entail_wit_6 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i <= n) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (i + 1 ) 64 )
|--
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg buf (i + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_7 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i > n) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg buf i 64 )
|--
  EX (buf_l: (@list Z)) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 x_pre n buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) (n))) ((sublist (n) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_8 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l_2: (@list Z)) (i: Z) (fill: Z) (tmp: Z) (n: Z) ,
  “ (tmp > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l_2)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l_2 ) ” 
  &&  “ (buf_l_2 = (app ((repeat_Z (0) (fill))) ((sublist (fill) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  EX (buf_l: (@list Z)) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= (fill - 1 )) ” 
  &&  “ ((fill - 1 ) < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp ((fill - 1 ) + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) (((fill - 1 ) + 1 )))) ((sublist (((fill - 1 ) + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_9 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l_2: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l_2)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l_2 ) ” 
  &&  “ (buf_l_2 = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (replace_Znth (fill) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app (buf_l_2) ((cons (0) (nil)))))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  EX (buf_l: (@list Z)) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= (tmp ÷ 10 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 (tmp ÷ 10 ) fill buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) (fill))) ((sublist (fill) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_10 := 
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (buf_l: (@list Z)) (i: Z) (fill: Z) (tmp: Z) (n: Z) ,
  “ (tmp <= 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp fill buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) (fill))) ((sublist (fill) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_11_1 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  (CharArray.undef_full retval (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.undef_full retval (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_11_2 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (i: Z) (fill: Z) (buf: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.undef_full retval (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.undef_full retval (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_12 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) (buf: Z) ,
  “ (n < shift_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.undef_full out (n + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (0) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre 0 out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_13 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l_2: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l_2 = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ”
  &&  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((Znth ((n - 1 ) - i ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) ((i + 1 )) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre (i + 1 ) out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_14 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) (buf: Z) ,
  “ (n >= shift_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.undef_full out (n + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (0) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre 0 out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_15_1 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l_2: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (((n - shift_pre ) + i ) >= n) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l_2 = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l_2 )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= (((n - shift_pre ) + i ) - n )) ” 
  &&  “ ((((n - shift_pre ) + i ) - n ) < n) ” 
  &&  “ ((((n - shift_pre ) + i ) - n ) = (circular_shift_index (n) (shift_pre) (i))) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_15_2 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l_2: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (((n - shift_pre ) + i ) < n) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l_2 = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l_2 )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= ((n - shift_pre ) + i )) ” 
  &&  “ (((n - shift_pre ) + i ) < n) ” 
  &&  “ (((n - shift_pre ) + i ) = (circular_shift_index (n) (shift_pre) (i))) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_16 := 
forall (shift_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (src: Z) (buf: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (src = (circular_shift_index (n) (shift_pre) (i))) ” 
  &&  “ (out_l_2 = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ”
  &&  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((Znth src (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) ((i + 1 )) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre (i + 1 ) out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_17_1 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l_2: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l_2 = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l_2 )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength (out_l))) ” 
  &&  “ (out_l = (circular_shift_output (x_pre) (shift_pre))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (i = n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out n out_l )
  **  (CharArray.undef_seg out n (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_17_2 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l_2: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l_2 = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l_2 ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l_2 )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength (out_l))) ” 
  &&  “ (out_l = (circular_shift_output (x_pre) (shift_pre))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (i = n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out n out_l )
  **  (CharArray.undef_seg out n (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_18 := 
forall (shift_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (buf: Z) (out: Z) ,
  “ (0 <= n) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (circular_shift_output (x_pre) (shift_pre))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l_2 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (out_l_2) (0)) <> 0)) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (i = n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full out (n + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (n + 1 ) (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  EX (out_l: (@list Z)) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength (out_l))) ” 
  &&  “ (out_l = (circular_shift_output (x_pre) (shift_pre))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (i = n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out (n + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p065_circular_shift_return_wit_1 := 
forall (shift_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (buf: Z) (out: Z) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (circular_shift_output (x_pre) (shift_pre))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l_2 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (out_l_2) (0)) <> 0)) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (i = n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out (n + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (scratch: Z)  (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (len = (Zlength (out_l))) ” 
  &&  “ (len = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.full scratch ((Zlength ((decimal_digits (x_pre)))) + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg scratch ((Zlength ((decimal_digits (x_pre)))) + 1 ) 64 )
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
forall (shift_pre: Z) (x_pre: Z) (buf: Z) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i <= n) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg buf i 64 )
|--
  “ (i <= n) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (((buf + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i buf i i 64 )
  **  (CharArray.full buf i (repeat_Z (0) (i)) )
.

Definition p065_circular_shift_partial_solve_wit_5 := 
forall (shift_pre: Z) (x_pre: Z) (buf_l: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  (CharArray.full buf (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 < tmp) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ ((Zlength (buf_l)) = n) ” 
  &&  “ (base_fill_full_state x_pre 10 tmp (fill + 1 ) buf_l ) ” 
  &&  “ (buf_l = (app ((repeat_Z (0) ((fill + 1 )))) ((sublist ((fill + 1 )) (n) ((decimal_digits (x_pre))))))) ”
  &&  (((buf + (fill * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i buf fill 0 (n + 1 ) (app (buf_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_partial_solve_wit_6_pure := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((n + 1 ) > 0) ”
.

Definition p065_circular_shift_partial_solve_wit_6_aux := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (fill: Z) (i: Z) (buf: Z) ,
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((n + 1 ) > 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_partial_solve_wit_6 := p065_circular_shift_partial_solve_wit_6_pure -> p065_circular_shift_partial_solve_wit_6_aux.

Definition p065_circular_shift_partial_solve_wit_7_pure := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (i: Z) (fill: Z) (buf: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "buf" ) )) # Ptr  |-> buf)
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((n + 1 ) > 0) ”
.

Definition p065_circular_shift_partial_solve_wit_7_aux := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (i: Z) (fill: Z) (buf: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
|--
  “ ((n + 1 ) > 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (((Zlength ((decimal_digits (x_pre)))) + 1 ) < 64) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
.

Definition p065_circular_shift_partial_solve_wit_7 := p065_circular_shift_partial_solve_wit_7_pure -> p065_circular_shift_partial_solve_wit_7_aux.

Definition p065_circular_shift_partial_solve_wit_8 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (((buf + (((n - 1 ) - i ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((n - 1 ) - i ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i buf ((n - 1 ) - i ) 0 (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_partial_solve_wit_9 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (buf: Z) (out_l: (@list Z)) (fill: Z) (tmp: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
.

Definition p065_circular_shift_partial_solve_wit_10 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (src: Z) (buf: Z) (out: Z) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (src = (circular_shift_index (n) (shift_pre) (i))) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (src = (circular_shift_index (n) (shift_pre) (i))) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (((buf + (src * sizeof(CHAR) ) )) # Char  |-> (Znth src (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i buf src 0 (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_partial_solve_wit_11 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (src: Z) (buf: Z) (out: Z) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (src = (circular_shift_index (n) (shift_pre) (i))) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ” 
  &&  “ (src = (circular_shift_index (n) (shift_pre) (i))) ” 
  &&  “ (out_l = (sublist (0) (i) ((circular_shift_output (x_pre) (shift_pre))))) ” 
  &&  “ (circular_shift_prefix x_pre shift_pre i out_l ) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out i out_l )
.

Definition p065_circular_shift_partial_solve_wit_12 := 
forall (shift_pre: Z) (x_pre: Z) (out_l: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (buf: Z) (out: Z) ,
  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength (out_l))) ” 
  &&  “ (out_l = (circular_shift_output (x_pre) (shift_pre))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (i = n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out n out_l )
  **  (CharArray.undef_seg out n (n + 1 ) )
|--
  “ (0 <= n) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (n = (Zlength ((decimal_digits (x_pre))))) ” 
  &&  “ (n = (Zlength (out_l))) ” 
  &&  “ (out_l = (circular_shift_output (x_pre) (shift_pre))) ” 
  &&  “ (problem_65_spec x_pre shift_pre out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 < n) ” 
  &&  “ ((n + 1 ) < 64) ” 
  &&  “ (i = n) ” 
  &&  “ (tmp <= 0) ” 
  &&  “ (fill = 0) ”
  &&  (((out + (n * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n n (n + 1 ) )
  **  (CharArray.full buf (n + 1 ) (app ((decimal_digits (x_pre))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg buf (n + 1 ) 64 )
  **  (CharArray.full out n out_l )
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
Axiom proof_of_p065_circular_shift_entail_wit_11_1 : p065_circular_shift_entail_wit_11_1.
Axiom proof_of_p065_circular_shift_entail_wit_11_2 : p065_circular_shift_entail_wit_11_2.
Axiom proof_of_p065_circular_shift_entail_wit_12 : p065_circular_shift_entail_wit_12.
Axiom proof_of_p065_circular_shift_entail_wit_13 : p065_circular_shift_entail_wit_13.
Axiom proof_of_p065_circular_shift_entail_wit_14 : p065_circular_shift_entail_wit_14.
Axiom proof_of_p065_circular_shift_entail_wit_15_1 : p065_circular_shift_entail_wit_15_1.
Axiom proof_of_p065_circular_shift_entail_wit_15_2 : p065_circular_shift_entail_wit_15_2.
Axiom proof_of_p065_circular_shift_entail_wit_16 : p065_circular_shift_entail_wit_16.
Axiom proof_of_p065_circular_shift_entail_wit_17_1 : p065_circular_shift_entail_wit_17_1.
Axiom proof_of_p065_circular_shift_entail_wit_17_2 : p065_circular_shift_entail_wit_17_2.
Axiom proof_of_p065_circular_shift_entail_wit_18 : p065_circular_shift_entail_wit_18.
Axiom proof_of_p065_circular_shift_return_wit_1 : p065_circular_shift_return_wit_1.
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
Axiom proof_of_p065_circular_shift_partial_solve_wit_12 : p065_circular_shift_partial_solve_wit_12.

End VC_Correct.
