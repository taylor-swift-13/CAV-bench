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

(*----- Function p065_circular_shift -----*)

Definition p065_circular_shift_safety_wit_1 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_2 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "tmp" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_3 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_4 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_5 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (x_pre >= INT_MIN) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (shift_pre >= INT_MIN) ” 
  &&  “ (0 >= INT_MIN) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_6 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  “ (64 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 64) ”
.

Definition p065_circular_shift_safety_wit_7 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_8 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg ( &( "buf" ) ) (i + 1 ) 64 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_9 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_10 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_11 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_12 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p065_circular_shift_safety_wit_13 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) i (replace_Znth (0) (48) ((repeat_Z (0) (i)))) )
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_14 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) i (replace_Znth (0) (48) ((repeat_Z (0) (i)))) )
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_15 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) i (replace_Znth (1) (0) ((replace_Znth (0) (48) ((repeat_Z (0) (i)))))) )
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "out" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_16 := 
forall (shift_pre: Z) (x_pre: Z) (tmp: Z) (n: Z) (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= (Zlength (digits))) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (((Zlength (digits)) - n )) (digits))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_17 := 
forall (shift_pre: Z) (x_pre: Z) (tmp: Z) (n: Z) (digits: (@list Z)) ,
  “ (tmp > 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= (Zlength (digits))) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (((Zlength (digits)) - n )) (digits))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
|--
  “ ((n + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition p065_circular_shift_safety_wit_18 := 
forall (shift_pre: Z) (x_pre: Z) (tmp: Z) (n: Z) (digits: (@list Z)) ,
  “ (tmp > 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= (Zlength (digits))) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (((Zlength (digits)) - n )) (digits))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_19 := 
forall (shift_pre: Z) (x_pre: Z) (tmp: Z) (n: Z) (digits: (@list Z)) ,
  “ (tmp > 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= (Zlength (digits))) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (((Zlength (digits)) - n )) (digits))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_20 := 
forall (shift_pre: Z) (x_pre: Z) (tmp: Z) (n: Z) (digits: (@list Z)) ,
  “ (tmp > 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= (Zlength (digits))) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (((Zlength (digits)) - n )) (digits))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_21 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (tmp: Z) (i: Z) (fill: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_22 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (fill: Z) (tmp: Z) (n: Z) (digits: (@list Z)) ,
  “ (i <= n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_23 := 
forall (shift_pre: Z) (x_pre: Z) (i: Z) (fill: Z) (tmp: Z) (n: Z) (digits: (@list Z)) ,
  “ (0 <= 64) ” 
  &&  “ (i <= n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (replace_Znth (i) (0) ((repeat_Z (0) (64)))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_24 := 
forall (shift_pre: Z) (x_pre: Z) (tmp: Z) (fill: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (fill) (digits))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) (fill))) ((app ((sublist (fill) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_25 := 
forall (shift_pre: Z) (x_pre: Z) (tmp: Z) (fill: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (tmp > 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (fill) (digits))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) (fill))) ((app ((sublist (fill) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ ((fill - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (fill - 1 )) ”
.

Definition p065_circular_shift_safety_wit_26 := 
forall (shift_pre: Z) (x_pre: Z) (tmp: Z) (fill: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (tmp > 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (fill) (digits))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) (fill))) ((app ((sublist (fill) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_27 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (fill: Z) (tmp: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ ((48 + (tmp % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (tmp % ( 10 ) ) )) ”
.

Definition p065_circular_shift_safety_wit_28 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (fill: Z) (tmp: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_29 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (fill: Z) (tmp: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p065_circular_shift_safety_wit_30 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (fill: Z) (tmp: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_31 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (fill: Z) (tmp: Z) ,
  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (replace_Znth (fill) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p065_circular_shift_safety_wit_32 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (fill: Z) (tmp: Z) ,
  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (replace_Znth (fill) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |->_)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p065_circular_shift_safety_wit_33 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ ((n + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition p065_circular_shift_safety_wit_34 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_35 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (retval: Z) ,
  “ (n < shift_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.undef_full retval (n + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_36 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (rev ((sublist ((n - i )) (n) (digits)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (((n - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - 1 ) - i )) ”
.

Definition p065_circular_shift_safety_wit_37 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (rev ((sublist ((n - i )) (n) (digits)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition p065_circular_shift_safety_wit_38 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (rev ((sublist ((n - i )) (n) (digits)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p065_circular_shift_safety_wit_39 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (0 <= 64) ” 
  &&  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full out (i + 1 ) (app ((rev ((sublist ((n - i )) (n) (digits))))) ((cons ((Znth ((n - 1 ) - i ) (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_40 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (retval: Z) ,
  “ (n >= shift_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.undef_full retval (n + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_41 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "src" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (((n - shift_pre ) + i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - shift_pre ) + i )) ”
.

Definition p065_circular_shift_safety_wit_42 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "src" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((n - shift_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - shift_pre )) ”
.

Definition p065_circular_shift_safety_wit_43 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (((n - shift_pre ) + i ) >= n) ” 
  &&  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "src" ) )) # Int  |-> ((n - shift_pre ) + i ))
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((((n - shift_pre ) + i ) - n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((n - shift_pre ) + i ) - n )) ”
.

Definition p065_circular_shift_safety_wit_44 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (src: Z) (out: Z) ,
  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((rotate_right_chars (digits) (shift_pre))))) ((cons ((Znth src (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p065_circular_shift_safety_wit_45 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (s: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s = (rotate_right_chars (digits) (shift_pre))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out n s )
  **  (CharArray.undef_seg out n (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_safety_wit_46 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (s: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s = (rev (digits))) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out n s )
  **  (CharArray.undef_seg out n (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p065_circular_shift_entail_wit_1 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (shift_pre >= INT_MIN) ” 
  &&  “ (0 >= INT_MIN) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
.

Definition p065_circular_shift_entail_wit_2 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (shift_pre >= INT_MIN) ” 
  &&  “ (0 >= INT_MIN) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
|--
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (x_pre >= INT_MIN) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (shift_pre >= INT_MIN) ” 
  &&  “ (0 >= INT_MIN) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.undef_full ( &( "buf" ) ) 64 )
.

Definition p065_circular_shift_entail_wit_3 := 
forall (shift_pre: Z) (x_pre: Z) ,
  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (x_pre >= INT_MIN) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (shift_pre <= INT_MAX) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (shift_pre >= INT_MIN) ” 
  &&  “ (0 >= INT_MIN) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (0 <= shift_pre) ”
  &&  (CharArray.undef_full ( &( "buf" ) ) 64 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) 0 64 )
.

Definition p065_circular_shift_entail_wit_4 := 
forall (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg ( &( "buf" ) ) (i + 1 ) 64 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg ( &( "buf" ) ) (i + 1 ) 64 )
.

Definition p065_circular_shift_entail_wit_5 := 
forall (shift_pre: Z) (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) i (replace_Znth (1) (0) ((replace_Znth (0) (48) ((repeat_Z (0) (i)))))) )
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
|--
  “ (1 = 1) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre (cons (48) (nil)) ) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((cons (48) ((cons (0) (nil))))) ((repeat_Z (0) (62)))) )
.

Definition p065_circular_shift_entail_wit_6 := 
forall (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= (Zlength (digits))) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre = (decimal_chars_value ((sublist (0) (((Zlength (digits)) - n )) (digits))))) ”
  &&  emp
.

Definition p065_circular_shift_entail_wit_7 := 
forall (x_pre: Z) (tmp: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (tmp > 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= (Zlength (digits_2))) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (((Zlength (digits_2)) - n )) (digits_2))))) ”
  &&  emp
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ ((n + 1 ) <= (Zlength (digits))) ” 
  &&  “ (0 <= (tmp ÷ 10 )) ” 
  &&  “ ((tmp ÷ 10 ) = (decimal_chars_value ((sublist (0) (((Zlength (digits)) - (n + 1 ) )) (digits))))) ”
  &&  emp
.

Definition p065_circular_shift_entail_wit_8 := 
forall (x_pre: Z) (tmp: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (tmp <= 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= (Zlength (digits_2))) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (((Zlength (digits_2)) - n )) (digits_2))))) ”
  &&  emp
|--
  EX (fill: Z)  (i: Z)  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
.

Definition p065_circular_shift_entail_wit_9 := 
forall (x_pre: Z) (digits_2: (@list Z)) (n: Z) (tmp: Z) (i: Z) (fill: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n + 1 )) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
.

Definition p065_circular_shift_entail_wit_10 := 
forall (x_pre: Z) (i: Z) (fill: Z) (tmp: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (0 <= 64) ” 
  &&  “ (i <= n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (replace_Znth (i) (0) ((repeat_Z (0) (64)))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
.

Definition p065_circular_shift_entail_wit_11 := 
forall (x_pre: Z) (i: Z) (fill: Z) (tmp: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (i > n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
.

Definition p065_circular_shift_entail_wit_12 := 
forall (x_pre: Z) (digits_2: (@list Z)) (n: Z) (tmp: Z) (i: Z) (fill: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre = (decimal_chars_value ((sublist (0) (n) (digits))))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) (n))) ((app ((sublist (n) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
.

Definition p065_circular_shift_entail_wit_13 := 
forall (x_pre: Z) (tmp: Z) (fill: Z) (i: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (tmp > 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (fill) (digits_2))))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) (fill))) ((app ((sublist (fill) (n) (digits_2))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= (fill - 1 )) ” 
  &&  “ ((fill - 1 ) < n) ” 
  &&  “ (0 < tmp) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) (((fill - 1 ) + 1 )))) ((app ((sublist (((fill - 1 ) + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
.

Definition p065_circular_shift_entail_wit_14 := 
forall (x_pre: Z) (digits_2: (@list Z)) (n: Z) (i: Z) (fill: Z) (tmp: Z) ,
  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (replace_Znth (fill) ((signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8))) ((app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits_2))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (0 <= (tmp ÷ 10 )) ” 
  &&  “ ((tmp ÷ 10 ) = (decimal_chars_value ((sublist (0) (fill) (digits))))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) (fill))) ((app ((sublist (fill) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
.

Definition p065_circular_shift_entail_wit_15 := 
forall (x_pre: Z) (tmp: Z) (fill: Z) (i: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (tmp <= 0) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= n) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (tmp = (decimal_chars_value ((sublist (0) (fill) (digits_2))))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) (fill))) ((app ((sublist (fill) (n) (digits_2))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
.

Definition p065_circular_shift_entail_wit_16_1 := 
forall (shift_pre: Z) (x_pre: Z) (n: Z) (tmp: Z) (i: Z) (fill: Z) (x: Z) ,
  “ (n = 1) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (DecimalCharsOfNonneg x (cons (48) (nil)) ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((cons (48) ((cons (0) (nil))))) ((repeat_Z (0) (62)))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
.

Definition p065_circular_shift_entail_wit_16_2 := 
forall (x_pre: Z) (digits_2: (@list Z)) (n: Z) (tmp: Z) (fill: Z) (i: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (i = (n + 1 )) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
.

Definition p065_circular_shift_entail_wit_17 := 
forall (shift_pre: Z) (x_pre: Z) (digits_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (retval: Z) ,
  “ (n < shift_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.undef_full retval (n + 1 ) )
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full retval 0 (rev ((sublist ((n - 0 )) (n) (digits)))) )
  **  (CharArray.undef_seg retval 0 (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_18 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (0 <= 64) ” 
  &&  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full out (i + 1 ) (app ((rev ((sublist ((n - i )) (n) (digits_2))))) ((cons ((Znth ((n - 1 ) - i ) (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out (i + 1 ) (rev ((sublist ((n - (i + 1 ) )) (n) (digits)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_19 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (i >= n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (rev ((sublist ((n - i )) (n) (digits_2)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n (rev (digits)) )
  **  (CharArray.undef_seg out n (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_20 := 
forall (shift_pre: Z) (x_pre: Z) (digits_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (retval: Z) ,
  “ (n >= shift_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.undef_full retval (n + 1 ) )
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full retval 0 (sublist (0) (0) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg retval 0 (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_21_1 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (((n - shift_pre ) + i ) >= n) ” 
  &&  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits_2) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (((n - shift_pre ) + i ) - n )) ” 
  &&  “ ((((n - shift_pre ) + i ) - n ) < n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_21_2 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (((n - shift_pre ) + i ) < n) ” 
  &&  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits_2) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= ((n - shift_pre ) + i )) ” 
  &&  “ (((n - shift_pre ) + i ) < n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_22 := 
forall (shift_pre: Z) (x_pre: Z) (digits_2: (@list Z)) (n: Z) (i: Z) (src: Z) (out: Z) ,
  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((rotate_right_chars (digits_2) (shift_pre))))) ((cons ((Znth src (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_23 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits_2: (@list Z)) ,
  “ (i >= n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits_2) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  EX (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n (rotate_right_chars (digits) (shift_pre)) )
  **  (CharArray.undef_seg out n (n + 1 ) )
.

Definition p065_circular_shift_entail_wit_24_1 := 
forall (shift_pre: Z) (x_pre: Z) (digits_2: (@list Z)) (n: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n (rev (digits_2)) )
  **  (CharArray.undef_seg out n (n + 1 ) )
|--
  (EX (s: (@list Z))  (fill: Z)  (tmp: Z)  (i: Z)  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s = (rotate_right_chars (digits) (shift_pre))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n s )
  **  (CharArray.undef_seg out n (n + 1 ) ))
  ||
  (EX (s: (@list Z))  (fill_2: Z)  (tmp_2: Z)  (i_2: Z)  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n) ” 
  &&  “ (tmp_2 = 0) ” 
  &&  “ (fill_2 = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s = (rev (digits))) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "tmp" ) )) # Int  |-> tmp_2)
  **  ((( &( "fill" ) )) # Int  |-> fill_2)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n s )
  **  (CharArray.undef_seg out n (n + 1 ) ))
.

Definition p065_circular_shift_entail_wit_24_2 := 
forall (shift_pre: Z) (x_pre: Z) (digits_2: (@list Z)) (n: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n (rotate_right_chars (digits_2) (shift_pre)) )
  **  (CharArray.undef_seg out n (n + 1 ) )
|--
  (EX (s: (@list Z))  (fill: Z)  (tmp: Z)  (i: Z)  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s = (rotate_right_chars (digits) (shift_pre))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n s )
  **  (CharArray.undef_seg out n (n + 1 ) ))
  ||
  (EX (s: (@list Z))  (fill_2: Z)  (tmp_2: Z)  (i_2: Z)  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n) ” 
  &&  “ (tmp_2 = 0) ” 
  &&  “ (fill_2 = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s = (rev (digits))) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "tmp" ) )) # Int  |-> tmp_2)
  **  ((( &( "fill" ) )) # Int  |-> fill_2)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n s )
  **  (CharArray.undef_seg out n (n + 1 ) ))
.

Definition p065_circular_shift_entail_wit_25_1 := 
forall (shift_pre: Z) (x_pre: Z) (digits_2: (@list Z)) (s_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) ,
  “ (0 <= n) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s_2 = (rotate_right_chars (digits_2) (shift_pre))) ”
  &&  (CharArray.full out (n + 1 ) (app (s_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (n + 1 ) (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  (EX (s: (@list Z))  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s = (rotate_right_chars (digits) (shift_pre))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out (n + 1 ) (app (s) ((cons (0) (nil)))) ))
  ||
  (EX (s: (@list Z))  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s = (rev (digits))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out (n + 1 ) (app (s) ((cons (0) (nil)))) ))
.

Definition p065_circular_shift_entail_wit_25_2 := 
forall (shift_pre: Z) (x_pre: Z) (digits_2: (@list Z)) (s_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) ,
  “ (0 <= n) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits_2 ) ” 
  &&  “ ((Zlength (digits_2)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s_2 = (rev (digits_2))) ”
  &&  (CharArray.full out (n + 1 ) (app (s_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (n + 1 ) (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits_2) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  (EX (s: (@list Z))  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s = (rotate_right_chars (digits) (shift_pre))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out (n + 1 ) (app (s) ((cons (0) (nil)))) ))
  ||
  (EX (s: (@list Z))  (digits: (@list Z)) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s = (rev (digits))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out (n + 1 ) (app (s) ((cons (0) (nil)))) ))
.

Definition p065_circular_shift_return_wit_1 := 
forall (shift_pre: Z) (x_pre: Z) (len: Z) (s: (@list Z)) (digits: (@list Z)) (s_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s_2 = (rev (digits))) ”
  &&  (CharArray.full out (n + 1 ) (app (s_2) ((cons (0) (nil)))) )
|--
  “ (out <> 0) ” 
  &&  “ (CircularShiftString x_pre shift_pre s ) ” 
  &&  “ ((Zlength (s)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 10) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (s) (0)) <> 0)) ”
  &&  (CharArray.full out (len + 1 ) (app (s) ((cons (0) (nil)))) )
.

Definition p065_circular_shift_return_wit_2 := 
forall (shift_pre: Z) (x_pre: Z) (len: Z) (s: (@list Z)) (digits: (@list Z)) (s_2: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s_2 = (rotate_right_chars (digits) (shift_pre))) ”
  &&  (CharArray.full out (n + 1 ) (app (s_2) ((cons (0) (nil)))) )
|--
  “ (out <> 0) ” 
  &&  “ (CircularShiftString x_pre shift_pre s ) ” 
  &&  “ ((Zlength (s)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 10) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (s) (0)) <> 0)) ”
  &&  (CharArray.full out (len + 1 ) (app (s) ((cons (0) (nil)))) )
.

Definition p065_circular_shift_partial_solve_wit_1 := 
forall (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (i < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  “ (i < 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (((( &( "buf" ) ) + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i ( &( "buf" ) ) i i 64 )
  **  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
.

Definition p065_circular_shift_partial_solve_wit_2 := 
forall (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg ( &( "buf" ) ) i 64 )
|--
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (((( &( "buf" ) ) + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i ( &( "buf" ) ) 0 0 i (repeat_Z (0) (i)) )
.

Definition p065_circular_shift_partial_solve_wit_3 := 
forall (x_pre: Z) (fill: Z) (tmp: Z) (n: Z) (i: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) i (replace_Znth (0) (48) ((repeat_Z (0) (i)))) )
|--
  “ (x_pre = 0) ” 
  &&  “ (i >= 64) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 64) ” 
  &&  “ (n = 0) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (((( &( "buf" ) ) + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i ( &( "buf" ) ) 1 0 i (replace_Znth (0) (48) ((repeat_Z (0) (i)))) )
.

Definition p065_circular_shift_partial_solve_wit_4 := 
forall (x_pre: Z) (i: Z) (fill: Z) (tmp: Z) (n: Z) (digits: (@list Z)) ,
  “ (i <= n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (repeat_Z (0) (64)) )
|--
  “ (0 <= 64) ” 
  &&  “ (i <= n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ”
  &&  (((( &( "buf" ) ) + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i ( &( "buf" ) ) i 0 64 (repeat_Z (0) (64)) )
.

Definition p065_circular_shift_partial_solve_wit_5 := 
forall (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (fill: Z) (tmp: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (i = (n + 1 )) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < n) ” 
  &&  “ (0 < tmp) ”
  &&  (((( &( "buf" ) ) + (fill * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i ( &( "buf" ) ) fill 0 64 (app ((app ((repeat_Z (0) ((fill + 1 )))) ((app ((sublist ((fill + 1 )) (n) (digits))) ((cons (0) (nil))))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
.

Definition p065_circular_shift_partial_solve_wit_6_pure := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ ((n + 1 ) > 0) ” 
  &&  “ ((n + 1 ) < INT_MAX) ”
.

Definition p065_circular_shift_partial_solve_wit_6_aux := 
forall (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
|--
  “ ((n + 1 ) > 0) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
.

Definition p065_circular_shift_partial_solve_wit_6 := p065_circular_shift_partial_solve_wit_6_pure -> p065_circular_shift_partial_solve_wit_6_aux.

Definition p065_circular_shift_partial_solve_wit_7 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (rev ((sublist ((n - i )) (n) (digits)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (((( &( "buf" ) ) + (((n - 1 ) - i ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((n - 1 ) - i ) (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) 0))
  **  (CharArray.missing_i ( &( "buf" ) ) ((n - 1 ) - i ) 0 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (rev ((sublist ((n - i )) (n) (digits)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_partial_solve_wit_8 := 
forall (shift_pre: Z) (x_pre: Z) (out: Z) (i: Z) (n: Z) (digits: (@list Z)) ,
  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (rev ((sublist ((n - i )) (n) (digits)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (0 <= 64) ” 
  &&  “ (i < n) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (rev ((sublist ((n - i )) (n) (digits)))) )
.

Definition p065_circular_shift_partial_solve_wit_9 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (src: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ”
  &&  (((( &( "buf" ) ) + (src * sizeof(CHAR) ) )) # Char  |-> (Znth src (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) 0))
  **  (CharArray.missing_i ( &( "buf" ) ) src 0 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
.

Definition p065_circular_shift_partial_solve_wit_10 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (n: Z) (i: Z) (src: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= src) ” 
  &&  “ (src < n) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out i (sublist (0) (i) ((rotate_right_chars (digits) (shift_pre)))) )
.

Definition p065_circular_shift_partial_solve_wit_11 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (s: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s = (rotate_right_chars (digits) (shift_pre))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n s )
  **  (CharArray.undef_seg out n (n + 1 ) )
|--
  “ (0 <= n) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (shift_pre <= n) ” 
  &&  “ (s = (rotate_right_chars (digits) (shift_pre))) ”
  &&  (((out + (n * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n n (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n s )
.

Definition p065_circular_shift_partial_solve_wit_12 := 
forall (shift_pre: Z) (x_pre: Z) (digits: (@list Z)) (s: (@list Z)) (n: Z) (i: Z) (tmp: Z) (fill: Z) (out: Z) ,
  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s = (rev (digits))) ”
  &&  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n s )
  **  (CharArray.undef_seg out n (n + 1 ) )
|--
  “ (0 <= n) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (DecimalCharsOfNonneg x_pre digits ) ” 
  &&  “ ((Zlength (digits)) = n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (n <= 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (tmp = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (n < shift_pre) ” 
  &&  “ (s = (rev (digits))) ”
  &&  (((out + (n * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n n (n + 1 ) )
  **  (CharArray.full ( &( "buf" ) ) 64 (app ((app (digits) ((cons (0) (nil))))) ((repeat_Z (0) ((64 - (n + 1 ) ))))) )
  **  (CharArray.full out n s )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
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
Axiom proof_of_p065_circular_shift_safety_wit_45 : p065_circular_shift_safety_wit_45.
Axiom proof_of_p065_circular_shift_safety_wit_46 : p065_circular_shift_safety_wit_46.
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
Axiom proof_of_p065_circular_shift_entail_wit_13 : p065_circular_shift_entail_wit_13.
Axiom proof_of_p065_circular_shift_entail_wit_14 : p065_circular_shift_entail_wit_14.
Axiom proof_of_p065_circular_shift_entail_wit_15 : p065_circular_shift_entail_wit_15.
Axiom proof_of_p065_circular_shift_entail_wit_16_1 : p065_circular_shift_entail_wit_16_1.
Axiom proof_of_p065_circular_shift_entail_wit_16_2 : p065_circular_shift_entail_wit_16_2.
Axiom proof_of_p065_circular_shift_entail_wit_17 : p065_circular_shift_entail_wit_17.
Axiom proof_of_p065_circular_shift_entail_wit_18 : p065_circular_shift_entail_wit_18.
Axiom proof_of_p065_circular_shift_entail_wit_19 : p065_circular_shift_entail_wit_19.
Axiom proof_of_p065_circular_shift_entail_wit_20 : p065_circular_shift_entail_wit_20.
Axiom proof_of_p065_circular_shift_entail_wit_21_1 : p065_circular_shift_entail_wit_21_1.
Axiom proof_of_p065_circular_shift_entail_wit_21_2 : p065_circular_shift_entail_wit_21_2.
Axiom proof_of_p065_circular_shift_entail_wit_22 : p065_circular_shift_entail_wit_22.
Axiom proof_of_p065_circular_shift_entail_wit_23 : p065_circular_shift_entail_wit_23.
Axiom proof_of_p065_circular_shift_entail_wit_24_1 : p065_circular_shift_entail_wit_24_1.
Axiom proof_of_p065_circular_shift_entail_wit_24_2 : p065_circular_shift_entail_wit_24_2.
Axiom proof_of_p065_circular_shift_entail_wit_25_1 : p065_circular_shift_entail_wit_25_1.
Axiom proof_of_p065_circular_shift_entail_wit_25_2 : p065_circular_shift_entail_wit_25_2.
Axiom proof_of_p065_circular_shift_return_wit_1 : p065_circular_shift_return_wit_1.
Axiom proof_of_p065_circular_shift_return_wit_2 : p065_circular_shift_return_wit_2.
Axiom proof_of_p065_circular_shift_partial_solve_wit_1 : p065_circular_shift_partial_solve_wit_1.
Axiom proof_of_p065_circular_shift_partial_solve_wit_2 : p065_circular_shift_partial_solve_wit_2.
Axiom proof_of_p065_circular_shift_partial_solve_wit_3 : p065_circular_shift_partial_solve_wit_3.
Axiom proof_of_p065_circular_shift_partial_solve_wit_4 : p065_circular_shift_partial_solve_wit_4.
Axiom proof_of_p065_circular_shift_partial_solve_wit_5 : p065_circular_shift_partial_solve_wit_5.
Axiom proof_of_p065_circular_shift_partial_solve_wit_6_pure : p065_circular_shift_partial_solve_wit_6_pure.
Axiom proof_of_p065_circular_shift_partial_solve_wit_6 : p065_circular_shift_partial_solve_wit_6.
Axiom proof_of_p065_circular_shift_partial_solve_wit_7 : p065_circular_shift_partial_solve_wit_7.
Axiom proof_of_p065_circular_shift_partial_solve_wit_8 : p065_circular_shift_partial_solve_wit_8.
Axiom proof_of_p065_circular_shift_partial_solve_wit_9 : p065_circular_shift_partial_solve_wit_9.
Axiom proof_of_p065_circular_shift_partial_solve_wit_10 : p065_circular_shift_partial_solve_wit_10.
Axiom proof_of_p065_circular_shift_partial_solve_wit_11 : p065_circular_shift_partial_solve_wit_11.
Axiom proof_of_p065_circular_shift_partial_solve_wit_12 : p065_circular_shift_partial_solve_wit_12.

End VC_Correct.
