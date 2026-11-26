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
Require Import p044_change_base.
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

(*----- Function p044_change_base -----*)

Definition p044_change_base_safety_wit_1 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_2 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  ((( &( "out0" ) )) # Ptr  |->_)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p044_change_base_safety_wit_3 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_4 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p044_change_base_safety_wit_5 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_6 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_7 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_8 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_9 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_10 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_11 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (digits <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_12 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_13 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (x_pre <= 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
|--
  “ False ”
.

Definition p044_change_base_safety_wit_14 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (x_pre > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p044_change_base_safety_wit_15 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (x_pre > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_16 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (digits <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p044_change_base_safety_wit_17 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (digits <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_18 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (digits <> 0) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_safety_wit_19 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (x_pre > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> x_pre)
|--
  “ ((x_pre <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_safety_wit_20 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (total: Z) (digits: Z) (out: Z) (i: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = digits) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < (total + 1 )) ” 
  &&  “ ((total + 1 ) < INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((total + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + 1 )) ”
.

Definition p044_change_base_safety_wit_21 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (total: Z) (digits: Z) (out: Z) (i: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = digits) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < (total + 1 )) ” 
  &&  “ ((total + 1 ) < INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_22 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (total: Z) (digits: Z) (out: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = digits) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < (total + 1 )) ” 
  &&  “ ((total + 1 ) < INT_MAX) ”
  &&  (CharArray.undef_full retval (total + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_23 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) ,
  “ (i <= total) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_24 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) ,
  “ (i <= total) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p044_change_base_safety_wit_25 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (x = 0) ” 
  &&  “ (digits = 0) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_26 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_27 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (x = 0) ” 
  &&  “ (digits = 0) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ False ”
.

Definition p044_change_base_safety_wit_28 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x <= 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ False ”
.

Definition p044_change_base_safety_wit_29 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ ((digits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits - 1 )) ”
.

Definition p044_change_base_safety_wit_30 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_31 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ ((48 + (x % ( base_pre ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (x % ( base_pre ) ) )) ”
.

Definition p044_change_base_safety_wit_32 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ ((x <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_safety_wit_33 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p044_change_base_safety_wit_34 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth ((digits - 1 )) ((signed_last_nbits ((48 + (x % ( base_pre ) ) )) (8))) ((app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))))) )
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((x <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_entail_wit_1 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  emp
|--
  (“ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (0 <> 0) ”
  &&  emp)
  ||
  (“ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  emp)
.

Definition p044_change_base_entail_wit_2_1 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (x_pre > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  ((( &( "t" ) )) # Int  |-> (x_pre ÷ base_pre ))
|--
  (EX (t: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ ((digits + 1 ) <> 0) ”
  &&  ((( &( "t" ) )) # Int  |-> t))
  ||
  (“ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  ((( &( "t" ) )) # Int  |-> x_pre))
.

Definition p044_change_base_entail_wit_2_2 := 
forall (base_pre: Z) (x_pre: Z) (t_2: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t_2 > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t_2) ” 
  &&  “ (t_2 <= x_pre) ” 
  &&  “ (digits <> 0) ”
  &&  ((( &( "t" ) )) # Int  |-> (t_2 ÷ base_pre ))
|--
  (EX (t: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ ((digits + 1 ) <> 0) ”
  &&  ((( &( "t" ) )) # Int  |-> t))
  ||
  (“ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ”
  &&  ((( &( "t" ) )) # Int  |-> x_pre))
.

Definition p044_change_base_entail_wit_3 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (digits: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t <= 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (digits <> 0) ”
  &&  emp
|--
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = digits) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < (digits + 1 )) ” 
  &&  “ ((digits + 1 ) < INT_MAX) ”
  &&  emp
.

Definition p044_change_base_entail_wit_4 := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (total: Z) (digits: Z) (out: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = digits) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < (total + 1 )) ” 
  &&  “ ((total + 1 ) < INT_MAX) ”
  &&  (CharArray.undef_full retval (total + 1 ) )
|--
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (total + 1 )) ”
  &&  (CharArray.full retval 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg retval 0 (total + 1 ) )
.

Definition p044_change_base_entail_wit_5 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) ,
  “ (i <= total) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
|--
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
.

Definition p044_change_base_entail_wit_6 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) ,
  “ (i > total) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  (EX (done_digits: (@list Z)) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (digits = 0) ”
  &&  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) ))
  ||
  (EX (done_digits: (@list Z)) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (0 < digits) ”
  &&  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) ))
.

Definition p044_change_base_entail_wit_7 := 
forall (base_pre: Z) (x_pre: Z) (done_digits_2: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits_2)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits_2 ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth ((digits - 1 )) ((signed_last_nbits ((48 + (x % ( base_pre ) ) )) (8))) ((app ((repeat_Z (0) (digits))) ((app (done_digits_2) ((cons (0) (nil)))))))) )
|--
  (EX (done_digits: (@list Z)) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (digits - 1 )) ” 
  &&  “ ((digits - 1 ) <= total) ” 
  &&  “ (0 <= (x ÷ base_pre )) ” 
  &&  “ ((Zlength (done_digits)) = (total - (digits - 1 ) )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ ((x ÷ base_pre ) = 0) ” 
  &&  “ ((digits - 1 ) = 0) ”
  &&  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) ((digits - 1 )))) ((app (done_digits) ((cons (0) (nil)))))) ))
  ||
  (EX (done_digits: (@list Z)) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (digits - 1 )) ” 
  &&  “ ((digits - 1 ) <= total) ” 
  &&  “ (0 <= (x ÷ base_pre )) ” 
  &&  “ ((Zlength (done_digits)) = (total - (digits - 1 ) )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < (x ÷ base_pre )) ” 
  &&  “ (0 < (digits - 1 )) ”
  &&  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) ((digits - 1 )))) ((app (done_digits) ((cons (0) (nil)))))) ))
.

Definition p044_change_base_return_wit_1 := 
forall (base_pre: Z) (x_pre: Z) (digits: (@list Z)) (done_digits: (@list Z)) (x: Z) (digits_2: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x <= 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits_2) ” 
  &&  “ (digits_2 <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits_2 )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (x = 0) ” 
  &&  “ (digits_2 = 0) ”
  &&  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits_2))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ (out <> 0) ” 
  &&  “ (p044_change_base_spec x_pre base_pre digits ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (digits)))) -> ((Znth (k) (digits) (0)) <> 0)) ”
  &&  (CharArray.full out ((Zlength (digits)) + 1 ) (app (digits) ((cons (0) (nil)))) )
.

Definition p044_change_base_return_wit_2 := 
forall (base_pre: Z) (x_pre: Z) (digits: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (retval <> 0) ” 
  &&  “ (p044_change_base_spec x_pre base_pre digits ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (digits)))) -> ((Znth (k) (digits) (0)) <> 0)) ”
  &&  (CharArray.full retval ((Zlength (digits)) + 1 ) (app (digits) ((cons (0) (nil)))) )
.

Definition p044_change_base_partial_solve_wit_1_pure := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  ((( &( "out0" ) )) # Ptr  |->_)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (2 > 0) ” 
  &&  “ (2 < INT_MAX) ”
.

Definition p044_change_base_partial_solve_wit_1_aux := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  emp
|--
  “ (2 > 0) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  emp
.

Definition p044_change_base_partial_solve_wit_1 := p044_change_base_partial_solve_wit_1_pure -> p044_change_base_partial_solve_wit_1_aux.

Definition p044_change_base_partial_solve_wit_2 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 2 )
.

Definition p044_change_base_partial_solve_wit_3 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
.

Definition p044_change_base_partial_solve_wit_4_pure := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (total: Z) (digits: Z) (out: Z) (i: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = digits) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < (total + 1 )) ” 
  &&  “ ((total + 1 ) < INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((total + 1 ) > 0) ” 
  &&  “ ((total + 1 ) < INT_MAX) ”
.

Definition p044_change_base_partial_solve_wit_4_aux := 
forall (base_pre: Z) (x_pre: Z) (t: Z) (total: Z) (digits: Z) (out: Z) (i: Z) ,
  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = digits) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < (total + 1 )) ” 
  &&  “ ((total + 1 ) < INT_MAX) ”
  &&  emp
|--
  “ ((total + 1 ) > 0) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = digits) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < (total + 1 )) ” 
  &&  “ ((total + 1 ) < INT_MAX) ”
  &&  emp
.

Definition p044_change_base_partial_solve_wit_4 := p044_change_base_partial_solve_wit_4_pure -> p044_change_base_partial_solve_wit_4_aux.

Definition p044_change_base_partial_solve_wit_5 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) ,
  “ (i <= total) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (i <= total) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((total + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (total + 1 ) )
  **  (CharArray.full out i (repeat_Z (0) (i)) )
.

Definition p044_change_base_partial_solve_wit_6 := 
forall (base_pre: Z) (x_pre: Z) (done_digits: (@list Z)) (x: Z) (digits: Z) (out: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  (CharArray.full out (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
|--
  “ (0 <= (total + 1 )) ” 
  &&  “ (x > 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((Zlength (done_digits)) = (total - digits )) ” 
  &&  “ (base_digit_chars base_pre done_digits ) ” 
  &&  “ (0 < x) ” 
  &&  “ (0 < digits) ”
  &&  (((out + ((digits - 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out (digits - 1 ) 0 (total + 1 ) (app ((repeat_Z (0) (digits))) ((app (done_digits) ((cons (0) (nil)))))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p044_change_base_safety_wit_1 : p044_change_base_safety_wit_1.
Axiom proof_of_p044_change_base_safety_wit_2 : p044_change_base_safety_wit_2.
Axiom proof_of_p044_change_base_safety_wit_3 : p044_change_base_safety_wit_3.
Axiom proof_of_p044_change_base_safety_wit_4 : p044_change_base_safety_wit_4.
Axiom proof_of_p044_change_base_safety_wit_5 : p044_change_base_safety_wit_5.
Axiom proof_of_p044_change_base_safety_wit_6 : p044_change_base_safety_wit_6.
Axiom proof_of_p044_change_base_safety_wit_7 : p044_change_base_safety_wit_7.
Axiom proof_of_p044_change_base_safety_wit_8 : p044_change_base_safety_wit_8.
Axiom proof_of_p044_change_base_safety_wit_9 : p044_change_base_safety_wit_9.
Axiom proof_of_p044_change_base_safety_wit_10 : p044_change_base_safety_wit_10.
Axiom proof_of_p044_change_base_safety_wit_11 : p044_change_base_safety_wit_11.
Axiom proof_of_p044_change_base_safety_wit_12 : p044_change_base_safety_wit_12.
Axiom proof_of_p044_change_base_safety_wit_13 : p044_change_base_safety_wit_13.
Axiom proof_of_p044_change_base_safety_wit_14 : p044_change_base_safety_wit_14.
Axiom proof_of_p044_change_base_safety_wit_15 : p044_change_base_safety_wit_15.
Axiom proof_of_p044_change_base_safety_wit_16 : p044_change_base_safety_wit_16.
Axiom proof_of_p044_change_base_safety_wit_17 : p044_change_base_safety_wit_17.
Axiom proof_of_p044_change_base_safety_wit_18 : p044_change_base_safety_wit_18.
Axiom proof_of_p044_change_base_safety_wit_19 : p044_change_base_safety_wit_19.
Axiom proof_of_p044_change_base_safety_wit_20 : p044_change_base_safety_wit_20.
Axiom proof_of_p044_change_base_safety_wit_21 : p044_change_base_safety_wit_21.
Axiom proof_of_p044_change_base_safety_wit_22 : p044_change_base_safety_wit_22.
Axiom proof_of_p044_change_base_safety_wit_23 : p044_change_base_safety_wit_23.
Axiom proof_of_p044_change_base_safety_wit_24 : p044_change_base_safety_wit_24.
Axiom proof_of_p044_change_base_safety_wit_25 : p044_change_base_safety_wit_25.
Axiom proof_of_p044_change_base_safety_wit_26 : p044_change_base_safety_wit_26.
Axiom proof_of_p044_change_base_safety_wit_27 : p044_change_base_safety_wit_27.
Axiom proof_of_p044_change_base_safety_wit_28 : p044_change_base_safety_wit_28.
Axiom proof_of_p044_change_base_safety_wit_29 : p044_change_base_safety_wit_29.
Axiom proof_of_p044_change_base_safety_wit_30 : p044_change_base_safety_wit_30.
Axiom proof_of_p044_change_base_safety_wit_31 : p044_change_base_safety_wit_31.
Axiom proof_of_p044_change_base_safety_wit_32 : p044_change_base_safety_wit_32.
Axiom proof_of_p044_change_base_safety_wit_33 : p044_change_base_safety_wit_33.
Axiom proof_of_p044_change_base_safety_wit_34 : p044_change_base_safety_wit_34.
Axiom proof_of_p044_change_base_entail_wit_1 : p044_change_base_entail_wit_1.
Axiom proof_of_p044_change_base_entail_wit_2_1 : p044_change_base_entail_wit_2_1.
Axiom proof_of_p044_change_base_entail_wit_2_2 : p044_change_base_entail_wit_2_2.
Axiom proof_of_p044_change_base_entail_wit_3 : p044_change_base_entail_wit_3.
Axiom proof_of_p044_change_base_entail_wit_4 : p044_change_base_entail_wit_4.
Axiom proof_of_p044_change_base_entail_wit_5 : p044_change_base_entail_wit_5.
Axiom proof_of_p044_change_base_entail_wit_6 : p044_change_base_entail_wit_6.
Axiom proof_of_p044_change_base_entail_wit_7 : p044_change_base_entail_wit_7.
Axiom proof_of_p044_change_base_return_wit_1 : p044_change_base_return_wit_1.
Axiom proof_of_p044_change_base_return_wit_2 : p044_change_base_return_wit_2.
Axiom proof_of_p044_change_base_partial_solve_wit_1_pure : p044_change_base_partial_solve_wit_1_pure.
Axiom proof_of_p044_change_base_partial_solve_wit_1 : p044_change_base_partial_solve_wit_1.
Axiom proof_of_p044_change_base_partial_solve_wit_2 : p044_change_base_partial_solve_wit_2.
Axiom proof_of_p044_change_base_partial_solve_wit_3 : p044_change_base_partial_solve_wit_3.
Axiom proof_of_p044_change_base_partial_solve_wit_4_pure : p044_change_base_partial_solve_wit_4_pure.
Axiom proof_of_p044_change_base_partial_solve_wit_4 : p044_change_base_partial_solve_wit_4.
Axiom proof_of_p044_change_base_partial_solve_wit_5 : p044_change_base_partial_solve_wit_5.
Axiom proof_of_p044_change_base_partial_solve_wit_6 : p044_change_base_partial_solve_wit_6.

End VC_Correct.
