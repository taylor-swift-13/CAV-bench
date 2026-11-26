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
Require Import p015_string_sequence.
Require Import p015_string_sequence.
Require Import base_conversion_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p015_string_sequence -----*)

Definition p015_string_sequence_safety_wit_1 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (((12 * (n_pre + 1 ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((12 * (n_pre + 1 ) ) + 1 )) ”
.

Definition p015_string_sequence_safety_wit_2 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((12 * (n_pre + 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (12 * (n_pre + 1 ) )) ”
.

Definition p015_string_sequence_safety_wit_3 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((n_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + 1 )) ”
.

Definition p015_string_sequence_safety_wit_4 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (12 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 12) ”
.

Definition p015_string_sequence_safety_wit_5 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_6 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_7 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((12 * (n_pre + 1 ) ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_8 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval ((12 * (n_pre + 1 ) ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_9 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval ((12 * (n_pre + 1 ) ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_10 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval ((12 * (n_pre + 1 ) ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p015_string_sequence_safety_wit_11 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_12 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "t" ) )) # Int  |->_)
  **  (CharArray.undef_seg retval (0 + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_13 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg retval (0 + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_14 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg retval (0 + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_15 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg retval (0 + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_16 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg retval (0 + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_17 := 
forall (out: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (out_l: (@list Z)) (k: Z) (n: Z) (i: Z) ,
  “ (i <= n) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= fill) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "t" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_18 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_19 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p015_string_sequence_safety_wit_20 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_21 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_22 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_23 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p015_string_sequence_safety_wit_24 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  (CharArray.full out (k + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p015_string_sequence_safety_wit_25 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  (CharArray.full out (k + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_26 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  (CharArray.full out (k + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_27 := 
forall (out: Z) (fill: Z) (t: Z) (n: Z) (cap: Z) (zeros: (@list Z)) (k: Z) (i: Z) (out_l: (@list Z)) (digits: Z) (j: Z) ,
  “ (j < digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= digits) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (zeros = (repeat_Z (0) (j))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j ) (app (out_l) ((app ((cons (32) (nil))) (zeros)))) )
  **  (CharArray.undef_seg out (k + j ) (k + digits ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((k + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + j )) ”
.

Definition p015_string_sequence_safety_wit_28 := 
forall (out: Z) (fill: Z) (t: Z) (n: Z) (cap: Z) (zeros: (@list Z)) (k: Z) (i: Z) (out_l: (@list Z)) (digits: Z) (j: Z) ,
  “ (j < digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= digits) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (zeros = (repeat_Z (0) (j))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j ) (app (out_l) ((app ((cons (32) (nil))) (zeros)))) )
  **  (CharArray.undef_seg out (k + j ) (k + digits ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_29 := 
forall (out: Z) (fill: Z) (t: Z) (n: Z) (cap: Z) (zeros: (@list Z)) (k: Z) (i: Z) (out_l: (@list Z)) (digits: Z) (j: Z) ,
  “ (0 <= (k + j )) ” 
  &&  “ (j < digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= digits) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (zeros = (repeat_Z (0) (j))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full out ((k + j ) + 1 ) (app ((app (out_l) ((app ((cons (32) (nil))) (zeros))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((k + j ) + 1 ) (k + digits ) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p015_string_sequence_safety_wit_30 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_31 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((fill - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (fill - 1 )) ”
.

Definition p015_string_sequence_safety_wit_32 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_33 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((k + (fill - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + (fill - 1 ) )) ”
.

Definition p015_string_sequence_safety_wit_34 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((48 + (t % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (t % ( 10 ) ) )) ”
.

Definition p015_string_sequence_safety_wit_35 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_36 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p015_string_sequence_safety_wit_37 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_38 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  (((out + ((k + (fill - 1 ) ) * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (t % ( 10 ) ) )) (8)))
  **  (CharArray.undef_missing_i out (k + (fill - 1 ) ) k (k + fill ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_39 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  (((out + ((k + (fill - 1 ) ) * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (t % ( 10 ) ) )) (8)))
  **  (CharArray.undef_missing_i out (k + (fill - 1 ) ) k (k + fill ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> (fill - 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_40 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((k + digits ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + digits )) ”
.

Definition p015_string_sequence_safety_wit_41 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + digits ))
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p015_string_sequence_safety_wit_42 := 
forall (out: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (out_l: (@list Z)) (k: Z) (n: Z) (i: Z) ,
  “ (i > n) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= fill) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_entail_wit_1 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  EX (out_l: (@list Z)) ,
  “ (1 <= 1) ” 
  &&  “ (1 <= (n_pre + 1 )) ” 
  &&  “ (1 = (Zlength (out_l))) ” 
  &&  “ (out_l = (sequence_prefix (1))) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 < ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ”
  &&  (CharArray.full retval 1 out_l )
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
.

Definition p015_string_sequence_entail_wit_2 := 
forall (out: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (out_l_2: (@list Z)) (k: Z) (n: Z) (i: Z) ,
  “ (i <= n) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (k = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (sequence_prefix (i))) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= fill) ”
  &&  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k cap )
|--
  EX (out_l: (@list Z)) ,
  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 i 0 ) ”
  &&  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
.

Definition p015_string_sequence_entail_wit_3 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l_2: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l_2 = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k cap )
|--
  EX (out_l: (@list Z)) ,
  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 (t ÷ 10 ) (digits + 1 ) ) ”
  &&  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
.

Definition p015_string_sequence_entail_wit_4 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l_2: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l_2 = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  (CharArray.full out (k + 1 ) (app (out_l_2) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
|--
  EX (zeros: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ ((k + 1 ) = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (zeros = (repeat_Z (0) (0))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (((k + 1 ) + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full out ((k + 1 ) + 0 ) (app (out_l) ((app ((cons (32) (nil))) (zeros)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 0 ) ((k + 1 ) + digits ) )
  **  (CharArray.undef_seg out ((k + 1 ) + digits ) cap )
.

Definition p015_string_sequence_entail_wit_5 := 
forall (out: Z) (fill: Z) (t: Z) (n: Z) (cap: Z) (zeros_2: (@list Z)) (k: Z) (i: Z) (out_l_2: (@list Z)) (digits: Z) (j: Z) ,
  “ (0 <= (k + j )) ” 
  &&  “ (j < digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= digits) ” 
  &&  “ (out_l_2 = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l_2)) + 1 )) ” 
  &&  “ (zeros_2 = (repeat_Z (0) (j))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full out ((k + j ) + 1 ) (app ((app (out_l_2) ((app ((cons (32) (nil))) (zeros_2))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((k + j ) + 1 ) (k + digits ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  EX (zeros: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= digits) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (zeros = (repeat_Z (0) ((j + 1 )))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full out (k + (j + 1 ) ) (app (out_l) ((app ((cons (32) (nil))) (zeros)))) )
  **  (CharArray.undef_seg out (k + (j + 1 ) ) (k + digits ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
.

Definition p015_string_sequence_entail_wit_6 := 
forall (out: Z) (fill: Z) (t: Z) (n: Z) (cap: Z) (zeros: (@list Z)) (k: Z) (i: Z) (out_l_2: (@list Z)) (digits: Z) (j: Z) ,
  “ (j >= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= digits) ” 
  &&  “ (out_l_2 = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l_2)) + 1 )) ” 
  &&  “ (zeros = (repeat_Z (0) (j))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full out (k + j ) (app (out_l_2) ((app ((cons (32) (nil))) (zeros)))) )
  **  (CharArray.undef_seg out (k + j ) (k + digits ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  EX (seg_content: (@list Z))  (out_l: (@list Z)) ,
  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= digits) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i > 0) -> (digits > 0)) ” 
  &&  “ (base_fill_full_state i 10 i digits seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + digits ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
.

Definition p015_string_sequence_entail_wit_7 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content_2: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l_2: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l_2 = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l_2)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content_2 ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  (((out + ((k + (fill - 1 ) ) * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (t % ( 10 ) ) )) (8)))
  **  (CharArray.undef_missing_i out (k + (fill - 1 ) ) k (k + fill ) )
  **  (CharArray.full out k (app (out_l_2) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  EX (seg_content: (@list Z))  (out_l: (@list Z)) ,
  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= (fill - 1 )) ” 
  &&  “ ((fill - 1 ) <= digits) ” 
  &&  “ (0 <= (t ÷ 10 )) ” 
  &&  “ (((t ÷ 10 ) > 0) -> ((fill - 1 ) > 0)) ” 
  &&  “ (base_fill_full_state i 10 (t ÷ 10 ) (fill - 1 ) seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + (fill - 1 ) ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
.

Definition p015_string_sequence_entail_wit_8 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l_2: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l_2 = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l_2)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  (CharArray.full out k (app (out_l_2) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  EX (out_l: (@list Z)) ,
  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n + 1 )) ” 
  &&  “ ((k + digits ) = (Zlength (out_l))) ” 
  &&  “ (out_l = (sequence_prefix ((i + 1 )))) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (0 <= (k + digits )) ” 
  &&  “ ((k + digits ) < cap) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= fill) ”
  &&  (CharArray.full out (k + digits ) out_l )
  **  (CharArray.undef_seg out (k + digits ) cap )
.

Definition p015_string_sequence_return_wit_1 := 
forall (n_pre: Z) (out: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap_2: Z) (out_l_2: (@list Z)) (k_2: Z) (n: Z) (i: Z) ,
  “ (i > n) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (k_2 = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (sequence_prefix (i))) ” 
  &&  “ (cap_2 = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < cap_2) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= fill) ”
  &&  (CharArray.full out (k_2 + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (k_2 + 1 ) cap_2 )
|--
  EX (cap: Z)  (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (len = (Zlength (out_l))) ” 
  &&  “ (problem_15_spec n_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (len + 1 ) cap )
.

Definition p015_string_sequence_partial_solve_wit_1_pure := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (((12 * (n_pre + 1 ) ) + 1 ) > 0) ”
.

Definition p015_string_sequence_partial_solve_wit_1_aux := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  emp
|--
  “ (((12 * (n_pre + 1 ) ) + 1 ) > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  emp
.

Definition p015_string_sequence_partial_solve_wit_1 := p015_string_sequence_partial_solve_wit_1_pure -> p015_string_sequence_partial_solve_wit_1_aux.

Definition p015_string_sequence_partial_solve_wit_2 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  (CharArray.undef_full retval ((12 * (n_pre + 1 ) ) + 1 ) )
|--
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 ((12 * (n_pre + 1 ) ) + 1 ) )
.

Definition p015_string_sequence_partial_solve_wit_3 := 
forall (out: Z) (t: Z) (digits: Z) (fill: Z) (j: Z) (cap: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (base_count_state i 10 t digits ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k cap )
  **  (CharArray.full out k out_l )
.

Definition p015_string_sequence_partial_solve_wit_4 := 
forall (out: Z) (fill: Z) (t: Z) (n: Z) (cap: Z) (zeros: (@list Z)) (k: Z) (i: Z) (out_l: (@list Z)) (digits: Z) (j: Z) ,
  “ (j < digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= digits) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (zeros = (repeat_Z (0) (j))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  (CharArray.full out (k + j ) (app (out_l) ((app ((cons (32) (nil))) (zeros)))) )
  **  (CharArray.undef_seg out (k + j ) (k + digits ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (0 <= (k + j )) ” 
  &&  “ (j < digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= digits) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (zeros = (repeat_Z (0) (j))) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ”
  &&  (((out + ((k + j ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + j ) (k + j ) (k + digits ) )
  **  (CharArray.full out (k + j ) (app (out_l) ((app ((cons (32) (nil))) (zeros)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
.

Definition p015_string_sequence_partial_solve_wit_5 := 
forall (out: Z) (j: Z) (cap: Z) (seg_content: (@list Z)) (t: Z) (fill: Z) (digits: Z) (k: Z) (out_l: (@list Z)) (n: Z) (i: Z) ,
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out k (k + fill ) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (t > 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (k = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (digits = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ ((t > 0) -> (fill > 0)) ” 
  &&  “ (base_fill_full_state i 10 t fill seg_content ) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + digits ) <= cap) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ”
  &&  (((out + ((k + (fill - 1 ) ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + (fill - 1 ) ) k (k + fill ) )
  **  (CharArray.full out k (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
.

Definition p015_string_sequence_partial_solve_wit_6 := 
forall (out: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (out_l: (@list Z)) (k: Z) (n: Z) (i: Z) ,
  “ (i > n) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= fill) ”
  &&  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k cap )
|--
  “ (i > n) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n + 1 )) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (out_l = (sequence_prefix (i))) ” 
  &&  “ (cap = ((12 * (n + 1 ) ) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= fill) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k cap )
  **  (CharArray.full out k out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p015_string_sequence_safety_wit_1 : p015_string_sequence_safety_wit_1.
Axiom proof_of_p015_string_sequence_safety_wit_2 : p015_string_sequence_safety_wit_2.
Axiom proof_of_p015_string_sequence_safety_wit_3 : p015_string_sequence_safety_wit_3.
Axiom proof_of_p015_string_sequence_safety_wit_4 : p015_string_sequence_safety_wit_4.
Axiom proof_of_p015_string_sequence_safety_wit_5 : p015_string_sequence_safety_wit_5.
Axiom proof_of_p015_string_sequence_safety_wit_6 : p015_string_sequence_safety_wit_6.
Axiom proof_of_p015_string_sequence_safety_wit_7 : p015_string_sequence_safety_wit_7.
Axiom proof_of_p015_string_sequence_safety_wit_8 : p015_string_sequence_safety_wit_8.
Axiom proof_of_p015_string_sequence_safety_wit_9 : p015_string_sequence_safety_wit_9.
Axiom proof_of_p015_string_sequence_safety_wit_10 : p015_string_sequence_safety_wit_10.
Axiom proof_of_p015_string_sequence_safety_wit_11 : p015_string_sequence_safety_wit_11.
Axiom proof_of_p015_string_sequence_safety_wit_12 : p015_string_sequence_safety_wit_12.
Axiom proof_of_p015_string_sequence_safety_wit_13 : p015_string_sequence_safety_wit_13.
Axiom proof_of_p015_string_sequence_safety_wit_14 : p015_string_sequence_safety_wit_14.
Axiom proof_of_p015_string_sequence_safety_wit_15 : p015_string_sequence_safety_wit_15.
Axiom proof_of_p015_string_sequence_safety_wit_16 : p015_string_sequence_safety_wit_16.
Axiom proof_of_p015_string_sequence_safety_wit_17 : p015_string_sequence_safety_wit_17.
Axiom proof_of_p015_string_sequence_safety_wit_18 : p015_string_sequence_safety_wit_18.
Axiom proof_of_p015_string_sequence_safety_wit_19 : p015_string_sequence_safety_wit_19.
Axiom proof_of_p015_string_sequence_safety_wit_20 : p015_string_sequence_safety_wit_20.
Axiom proof_of_p015_string_sequence_safety_wit_21 : p015_string_sequence_safety_wit_21.
Axiom proof_of_p015_string_sequence_safety_wit_22 : p015_string_sequence_safety_wit_22.
Axiom proof_of_p015_string_sequence_safety_wit_23 : p015_string_sequence_safety_wit_23.
Axiom proof_of_p015_string_sequence_safety_wit_24 : p015_string_sequence_safety_wit_24.
Axiom proof_of_p015_string_sequence_safety_wit_25 : p015_string_sequence_safety_wit_25.
Axiom proof_of_p015_string_sequence_safety_wit_26 : p015_string_sequence_safety_wit_26.
Axiom proof_of_p015_string_sequence_safety_wit_27 : p015_string_sequence_safety_wit_27.
Axiom proof_of_p015_string_sequence_safety_wit_28 : p015_string_sequence_safety_wit_28.
Axiom proof_of_p015_string_sequence_safety_wit_29 : p015_string_sequence_safety_wit_29.
Axiom proof_of_p015_string_sequence_safety_wit_30 : p015_string_sequence_safety_wit_30.
Axiom proof_of_p015_string_sequence_safety_wit_31 : p015_string_sequence_safety_wit_31.
Axiom proof_of_p015_string_sequence_safety_wit_32 : p015_string_sequence_safety_wit_32.
Axiom proof_of_p015_string_sequence_safety_wit_33 : p015_string_sequence_safety_wit_33.
Axiom proof_of_p015_string_sequence_safety_wit_34 : p015_string_sequence_safety_wit_34.
Axiom proof_of_p015_string_sequence_safety_wit_35 : p015_string_sequence_safety_wit_35.
Axiom proof_of_p015_string_sequence_safety_wit_36 : p015_string_sequence_safety_wit_36.
Axiom proof_of_p015_string_sequence_safety_wit_37 : p015_string_sequence_safety_wit_37.
Axiom proof_of_p015_string_sequence_safety_wit_38 : p015_string_sequence_safety_wit_38.
Axiom proof_of_p015_string_sequence_safety_wit_39 : p015_string_sequence_safety_wit_39.
Axiom proof_of_p015_string_sequence_safety_wit_40 : p015_string_sequence_safety_wit_40.
Axiom proof_of_p015_string_sequence_safety_wit_41 : p015_string_sequence_safety_wit_41.
Axiom proof_of_p015_string_sequence_safety_wit_42 : p015_string_sequence_safety_wit_42.
Axiom proof_of_p015_string_sequence_entail_wit_1 : p015_string_sequence_entail_wit_1.
Axiom proof_of_p015_string_sequence_entail_wit_2 : p015_string_sequence_entail_wit_2.
Axiom proof_of_p015_string_sequence_entail_wit_3 : p015_string_sequence_entail_wit_3.
Axiom proof_of_p015_string_sequence_entail_wit_4 : p015_string_sequence_entail_wit_4.
Axiom proof_of_p015_string_sequence_entail_wit_5 : p015_string_sequence_entail_wit_5.
Axiom proof_of_p015_string_sequence_entail_wit_6 : p015_string_sequence_entail_wit_6.
Axiom proof_of_p015_string_sequence_entail_wit_7 : p015_string_sequence_entail_wit_7.
Axiom proof_of_p015_string_sequence_entail_wit_8 : p015_string_sequence_entail_wit_8.
Axiom proof_of_p015_string_sequence_return_wit_1 : p015_string_sequence_return_wit_1.
Axiom proof_of_p015_string_sequence_partial_solve_wit_1_pure : p015_string_sequence_partial_solve_wit_1_pure.
Axiom proof_of_p015_string_sequence_partial_solve_wit_1 : p015_string_sequence_partial_solve_wit_1.
Axiom proof_of_p015_string_sequence_partial_solve_wit_2 : p015_string_sequence_partial_solve_wit_2.
Axiom proof_of_p015_string_sequence_partial_solve_wit_3 : p015_string_sequence_partial_solve_wit_3.
Axiom proof_of_p015_string_sequence_partial_solve_wit_4 : p015_string_sequence_partial_solve_wit_4.
Axiom proof_of_p015_string_sequence_partial_solve_wit_5 : p015_string_sequence_partial_solve_wit_5.
Axiom proof_of_p015_string_sequence_partial_solve_wit_6 : p015_string_sequence_partial_solve_wit_6.

End VC_Correct.
