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
forall (n_pre: Z) (out: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_18 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_19 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_20 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_21 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((digits0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits0 + 1 )) ”
.

Definition p015_string_sequence_safety_wit_22 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_23 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((digits0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits0 + 1 )) ”
.

Definition p015_string_sequence_safety_wit_24 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_25 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> (digits0 + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((t0 <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_26 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> (digits0 + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_27 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> (digits0 + 1 ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((t0 <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_28 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> (digits0 + 1 ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_29 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p015_string_sequence_safety_wit_30 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p015_string_sequence_safety_wit_31 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p015_string_sequence_safety_wit_32 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_33 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p015_string_sequence_safety_wit_34 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_35 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_36 := 
forall (n_pre: Z) (out: Z) (fill0: Z) (j0: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_37 := 
forall (n_pre: Z) (t0: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
  **  (CharArray.undef_seg out (k + j0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |->_)
|--
  “ ((k + j0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + j0 )) ”
.

Definition p015_string_sequence_safety_wit_38 := 
forall (n_pre: Z) (fill0: Z) (t0: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
  **  (CharArray.undef_seg out (k + j0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
|--
  “ ((k + j0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + j0 )) ”
.

Definition p015_string_sequence_safety_wit_39 := 
forall (n_pre: Z) (fill0: Z) (t0: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
  **  (CharArray.undef_seg out (k + j0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_40 := 
forall (n_pre: Z) (t0: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
  **  (CharArray.undef_seg out (k + j0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_41 := 
forall (n_pre: Z) (t0: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (CharArray.full out ((k + j0 ) + 1 ) (app ((app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0))))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((k + j0 ) + 1 ) cap )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |->_)
|--
  “ ((j0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j0 + 1 )) ”
.

Definition p015_string_sequence_safety_wit_42 := 
forall (n_pre: Z) (fill0: Z) (t0: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (CharArray.full out ((k + j0 ) + 1 ) (app ((app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0))))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((k + j0 ) + 1 ) cap )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
|--
  “ ((j0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j0 + 1 )) ”
.

Definition p015_string_sequence_safety_wit_43 := 
forall (n_pre: Z) (out: Z) (j0: Z) (out_l: (@list Z)) (k: Z) (t0: Z) (fill0: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (CharArray.undef_seg out (k + digits0 ) cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_44 := 
forall (n_pre: Z) (out: Z) (j0: Z) (out_l: (@list Z)) (k: Z) (t0: Z) (fill0: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (CharArray.undef_seg out (k + digits0 ) cap )
|--
  “ ((fill0 - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (fill0 - 1 )) ”
.

Definition p015_string_sequence_safety_wit_45 := 
forall (n_pre: Z) (out: Z) (j0: Z) (out_l: (@list Z)) (k: Z) (t0: Z) (fill0: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (CharArray.undef_seg out (k + digits0 ) cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_46 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (j0: Z) (fill0: Z) (fill_addr_v: Z) (out_l: (@list Z)) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (fill_addr_v = (fill0 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + fill_addr_v )) ” 
  &&  “ ((k + fill_addr_v ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.missing_i out (k + fill_addr_v ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (((out + ((k + fill_addr_v ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
|--
  “ ((k + fill_addr_v ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + fill_addr_v )) ”
.

Definition p015_string_sequence_safety_wit_47 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (j0: Z) (fill0: Z) (fill_addr_v: Z) (out_l: (@list Z)) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (fill_addr_v = (fill0 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + fill_addr_v )) ” 
  &&  “ ((k + fill_addr_v ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.missing_i out (k + fill_addr_v ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (((out + ((k + fill_addr_v ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
|--
  “ ((48 + (t0 % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (t0 % ( 10 ) ) )) ”
.

Definition p015_string_sequence_safety_wit_48 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (j0: Z) (fill0: Z) (fill_addr_v: Z) (out_l: (@list Z)) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (fill_addr_v = (fill0 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + fill_addr_v )) ” 
  &&  “ ((k + fill_addr_v ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.missing_i out (k + fill_addr_v ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (((out + ((k + fill_addr_v ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
|--
  “ ((t0 <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_49 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (j0: Z) (fill0: Z) (fill_addr_v: Z) (out_l: (@list Z)) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (fill_addr_v = (fill0 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + fill_addr_v )) ” 
  &&  “ ((k + fill_addr_v ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.missing_i out (k + fill_addr_v ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (((out + ((k + fill_addr_v ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p015_string_sequence_safety_wit_50 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (j0: Z) (fill0: Z) (fill_addr_v: Z) (out_l: (@list Z)) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (fill_addr_v = (fill0 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + fill_addr_v )) ” 
  &&  “ ((k + fill_addr_v ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.missing_i out (k + fill_addr_v ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (((out + ((k + fill_addr_v ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_51 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (j0: Z) (fill0: Z) (fill_addr_v: Z) (out_l: (@list Z)) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (fill_addr_v = (fill0 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + fill_addr_v )) ” 
  &&  “ ((k + fill_addr_v ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.missing_i out (k + fill_addr_v ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (((out + ((k + fill_addr_v ) * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (t0 % ( 10 ) ) )) (8)))
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
|--
  “ ((t0 <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_52 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (j0: Z) (fill0: Z) (fill_addr_v: Z) (out_l: (@list Z)) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (fill_addr_v = (fill0 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + fill_addr_v )) ” 
  &&  “ ((k + fill_addr_v ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.missing_i out (k + fill_addr_v ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (((out + ((k + fill_addr_v ) * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (t0 % ( 10 ) ) )) (8)))
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_53 := 
forall (n_pre: Z) (j0: Z) (t_addr_v: Z) (digits_addr_v: Z) (fill_addr_v: Z) (cap: Z) (i: Z) (fill: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits_addr_v) ” 
  &&  “ (digits_addr_v = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (t_addr_v <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (fill_addr_v = 0) ” 
  &&  “ ((k + digits_addr_v ) < cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "t" ) )) # Int  |-> t_addr_v)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t_addr_v)
  **  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits_addr_v ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) ((base_digits (i) (10)))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap )
|--
  “ ((k + digits_addr_v ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + digits_addr_v )) ”
.

Definition p015_string_sequence_safety_wit_54 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (j0: Z) (fill0: Z) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = (Zlength ((sequence_prefix ((i + 1 )))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix ((i + 1 ))) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p015_string_sequence_safety_wit_55 := 
forall (n_pre: Z) (out: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (i > n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_56 := 
forall (n_pre: Z) (out: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (i > n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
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
  &&  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg retval (0 + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= (n_pre + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 < ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 = (Zlength ((sequence_prefix (1))))) ”
  &&  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full retval 1 (sequence_prefix (1)) )
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) ))
  ||
  (EX (fill0: Z)  (j0: Z)  (digits0: Z)  (t0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= (n_pre + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 < ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 = (Zlength ((sequence_prefix (1))))) ”
  &&  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  (CharArray.full retval 1 (sequence_prefix (1)) )
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) ))
.

Definition p015_string_sequence_entail_wit_2_1 := 
forall (n_pre: Z) (out: Z) (fill0_2: Z) (j0_2: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  ((( &( "j" ) )) # Int  |-> j0_2)
  **  ((( &( "fill" ) )) # Int  |-> fill0_2)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  (EX (fill0: Z)  (j0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (base_count_state i 10 i 0 ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap ))
  ||
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (base_count_state i 10 i 0 ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap ))
.

Definition p015_string_sequence_entail_wit_2_2 := 
forall (n_pre: Z) (out: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  (EX (fill0: Z)  (j0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (base_count_state i 10 i 0 ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap ))
  ||
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (base_count_state i 10 i 0 ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap ))
.

Definition p015_string_sequence_entail_wit_3_1 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  (EX (fill0: Z)  (j0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= (t0 ÷ 10 )) ” 
  &&  “ (0 <= (digits0 + 1 )) ” 
  &&  “ (base_count_state i 10 (t0 ÷ 10 ) (digits0 + 1 ) ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap ))
  ||
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= (t0 ÷ 10 )) ” 
  &&  “ (0 <= (digits0 + 1 )) ” 
  &&  “ (base_count_state i 10 (t0 ÷ 10 ) (digits0 + 1 ) ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap ))
.

Definition p015_string_sequence_entail_wit_3_2 := 
forall (n_pre: Z) (out: Z) (fill0_2: Z) (j0_2: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0_2)
  **  ((( &( "fill" ) )) # Int  |-> fill0_2)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  (EX (fill0: Z)  (j0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= (t0 ÷ 10 )) ” 
  &&  “ (0 <= (digits0 + 1 )) ” 
  &&  “ (base_count_state i 10 (t0 ÷ 10 ) (digits0 + 1 ) ) ”
  &&  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap ))
  ||
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= (t0 ÷ 10 )) ” 
  &&  “ (0 <= (digits0 + 1 )) ” 
  &&  “ (base_count_state i 10 (t0 ÷ 10 ) (digits0 + 1 ) ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap ))
.

Definition p015_string_sequence_entail_wit_4_1 := 
forall (n_pre: Z) (out: Z) (fill0_2: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "fill" ) )) # Int  |-> fill0_2)
|--
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ ((k + 1 ) = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (0 <= ((k + 1 ) + 0 )) ” 
  &&  “ (((k + 1 ) + 0 ) < cap) ”
  &&  (CharArray.full out ((k + 1 ) + 0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (0)))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 0 ) cap )
  **  ((( &( "fill" ) )) # Int  |->_))
  ||
  (EX (fill0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ ((k + 1 ) = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (0 <= ((k + 1 ) + 0 )) ” 
  &&  “ (((k + 1 ) + 0 ) < cap) ”
  &&  (CharArray.full out ((k + 1 ) + 0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (0)))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 0 ) cap )
  **  ((( &( "fill" ) )) # Int  |-> fill0))
.

Definition p015_string_sequence_entail_wit_4_2 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "fill" ) )) # Int  |->_)
|--
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ ((k + 1 ) = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (0 <= ((k + 1 ) + 0 )) ” 
  &&  “ (((k + 1 ) + 0 ) < cap) ”
  &&  (CharArray.full out ((k + 1 ) + 0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (0)))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 0 ) cap )
  **  ((( &( "fill" ) )) # Int  |->_))
  ||
  (EX (fill0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ ((k + 1 ) = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (0 <= ((k + 1 ) + 0 )) ” 
  &&  “ (((k + 1 ) + 0 ) < cap) ”
  &&  (CharArray.full out ((k + 1 ) + 0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (0)))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 0 ) cap )
  **  ((( &( "fill" ) )) # Int  |-> fill0))
.

Definition p015_string_sequence_entail_wit_5_1 := 
forall (n_pre: Z) (fill0_2: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (CharArray.full out ((k + j0 ) + 1 ) (app ((app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0))))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((k + j0 ) + 1 ) cap )
  **  ((( &( "fill" ) )) # Int  |-> fill0_2)
|--
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (j0 + 1 )) ” 
  &&  “ ((j0 + 1 ) <= digits0) ” 
  &&  “ (0 <= (k + (j0 + 1 ) )) ” 
  &&  “ ((k + (j0 + 1 ) ) < cap) ”
  &&  (CharArray.full out (k + (j0 + 1 ) ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) ((j0 + 1 ))))))) )
  **  (CharArray.undef_seg out (k + (j0 + 1 ) ) cap )
  **  ((( &( "fill" ) )) # Int  |->_))
  ||
  (EX (fill0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (j0 + 1 )) ” 
  &&  “ ((j0 + 1 ) <= digits0) ” 
  &&  “ (0 <= (k + (j0 + 1 ) )) ” 
  &&  “ ((k + (j0 + 1 ) ) < cap) ”
  &&  (CharArray.full out (k + (j0 + 1 ) ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) ((j0 + 1 ))))))) )
  **  (CharArray.undef_seg out (k + (j0 + 1 ) ) cap )
  **  ((( &( "fill" ) )) # Int  |-> fill0))
.

Definition p015_string_sequence_entail_wit_5_2 := 
forall (n_pre: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (CharArray.full out ((k + j0 ) + 1 ) (app ((app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0))))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((k + j0 ) + 1 ) cap )
  **  ((( &( "fill" ) )) # Int  |->_)
|--
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (j0 + 1 )) ” 
  &&  “ ((j0 + 1 ) <= digits0) ” 
  &&  “ (0 <= (k + (j0 + 1 ) )) ” 
  &&  “ ((k + (j0 + 1 ) ) < cap) ”
  &&  (CharArray.full out (k + (j0 + 1 ) ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) ((j0 + 1 ))))))) )
  **  (CharArray.undef_seg out (k + (j0 + 1 ) ) cap )
  **  ((( &( "fill" ) )) # Int  |->_))
  ||
  (EX (fill0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (j0 + 1 )) ” 
  &&  “ ((j0 + 1 ) <= digits0) ” 
  &&  “ (0 <= (k + (j0 + 1 ) )) ” 
  &&  “ ((k + (j0 + 1 ) ) < cap) ”
  &&  (CharArray.full out (k + (j0 + 1 ) ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) ((j0 + 1 ))))))) )
  **  (CharArray.undef_seg out (k + (j0 + 1 ) ) cap )
  **  ((( &( "fill" ) )) # Int  |-> fill0))
.

Definition p015_string_sequence_entail_wit_6_1 := 
forall (n_pre: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 >= digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
  **  (CharArray.undef_seg out (k + j0 ) cap )
  **  ((( &( "fill" ) )) # Int  |->_)
|--
  (EX (fill0: Z)  (digits_addr_v: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (j0 = digits0) ” 
  &&  “ (digits_addr_v = digits0) ” 
  &&  “ ((k + digits_addr_v ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "j" ) )) # Int  |-> digits0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  (CharArray.full out (k + digits_addr_v ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (digits_addr_v)))))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap ))
  ||
  (EX (digits_addr_v: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (j0 = digits0) ” 
  &&  “ (digits_addr_v = digits0) ” 
  &&  “ ((k + digits_addr_v ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "j" ) )) # Int  |-> digits0)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out (k + digits_addr_v ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (digits_addr_v)))))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap ))
.

Definition p015_string_sequence_entail_wit_6_2 := 
forall (n_pre: Z) (fill0_2: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 >= digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
  **  (CharArray.undef_seg out (k + j0 ) cap )
  **  ((( &( "fill" ) )) # Int  |-> fill0_2)
|--
  (EX (fill0: Z)  (digits_addr_v: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (j0 = digits0) ” 
  &&  “ (digits_addr_v = digits0) ” 
  &&  “ ((k + digits_addr_v ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "j" ) )) # Int  |-> digits0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  (CharArray.full out (k + digits_addr_v ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (digits_addr_v)))))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap ))
  ||
  (EX (digits_addr_v: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (j0 = digits0) ” 
  &&  “ (digits_addr_v = digits0) ” 
  &&  “ ((k + digits_addr_v ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "j" ) )) # Int  |-> digits0)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out (k + digits_addr_v ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (digits_addr_v)))))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap ))
.

Definition p015_string_sequence_entail_wit_7_1 := 
forall (n_pre: Z) (digits_addr_v: Z) (j_addr_v: Z) (cap: Z) (i: Z) (j: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= j_addr_v) ” 
  &&  “ (j_addr_v = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (j = j_addr_v) ” 
  &&  “ (digits_addr_v = j_addr_v) ” 
  &&  “ ((k + digits_addr_v ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  (CharArray.full out (k + digits_addr_v ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (digits_addr_v)))))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= j_addr_v) ” 
  &&  “ (j_addr_v = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= j_addr_v) ” 
  &&  “ (j_addr_v <= j_addr_v) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((k + j_addr_v ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j_addr_v) ” 
  &&  “ (base_fill_full_state i 10 i j_addr_v out_l ) ”
  &&  (CharArray.full out (k + j_addr_v ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (CharArray.undef_seg out (k + j_addr_v ) cap )
.

Definition p015_string_sequence_entail_wit_7_2 := 
forall (n_pre: Z) (digits_addr_v: Z) (j_addr_v: Z) (cap: Z) (i: Z) (j: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= j_addr_v) ” 
  &&  “ (j_addr_v = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (j = j_addr_v) ” 
  &&  “ (digits_addr_v = j_addr_v) ” 
  &&  “ ((k + digits_addr_v ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  (CharArray.full out (k + digits_addr_v ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (digits_addr_v)))))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= j_addr_v) ” 
  &&  “ (j_addr_v = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= j_addr_v) ” 
  &&  “ (j_addr_v <= j_addr_v) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((k + j_addr_v ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j_addr_v) ” 
  &&  “ (base_fill_full_state i 10 i j_addr_v out_l ) ”
  &&  (CharArray.full out (k + j_addr_v ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (CharArray.undef_seg out (k + j_addr_v ) cap )
.

Definition p015_string_sequence_entail_wit_8 := 
forall (n_pre: Z) (out: Z) (out_l_2: (@list Z)) (k: Z) (t0: Z) (fill0: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (t0 > 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((Zlength (out_l_2)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l_2 ) ”
  &&  (CharArray.full out (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l_2)) )
  **  (CharArray.undef_seg out (k + digits0 ) cap )
|--
  EX (out_l: (@list Z))  (fill0_2: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0_2) ” 
  &&  “ (fill0_2 <= digits0) ” 
  &&  “ ((fill0 - 1 ) = (fill0_2 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + (fill0 - 1 ) )) ” 
  &&  “ ((k + (fill0 - 1 ) ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0_2 out_l ) ”
  &&  (CharArray.missing_i out (k + (fill0 - 1 ) ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (((out + ((k + (fill0 - 1 ) ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "fill" ) )) # Int  |-> (fill0 - 1 ))
.

Definition p015_string_sequence_entail_wit_9 := 
forall (n_pre: Z) (t0: Z) (digits0: Z) (fill0: Z) (fill_addr_v: Z) (out_l_2: (@list Z)) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 < fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (fill_addr_v = (fill0 - 1 )) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= (k + fill_addr_v )) ” 
  &&  “ ((k + fill_addr_v ) < (k + digits0 )) ” 
  &&  “ ((Zlength (out_l_2)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l_2 ) ”
  &&  (CharArray.missing_i out (k + fill_addr_v ) 0 (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l_2)) )
  **  (((out + ((k + fill_addr_v ) * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (t0 % ( 10 ) ) )) (8)))
  **  (CharArray.undef_seg out (k + digits0 ) cap )
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill_addr_v) ” 
  &&  “ (fill_addr_v <= digits0) ” 
  &&  “ (0 <= (t0 ÷ 10 )) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 (t0 ÷ 10 ) fill_addr_v out_l ) ”
  &&  (CharArray.full out (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (CharArray.undef_seg out (k + digits0 ) cap )
.

Definition p015_string_sequence_entail_wit_10 := 
forall (n_pre: Z) (out: Z) (out_l: (@list Z)) (k: Z) (t0: Z) (fill0: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (0 <= fill0) ” 
  &&  “ (fill0 <= digits0) ” 
  &&  “ (0 <= t0) ” 
  &&  “ ((k + digits0 ) <= cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = digits0) ” 
  &&  “ (base_fill_full_state i 10 t0 fill0 out_l ) ”
  &&  (CharArray.full out (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) (out_l)) )
  **  (CharArray.undef_seg out (k + digits0 ) cap )
|--
  EX (fill_addr_v: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (t0 <= 0) ” 
  &&  “ (fill0 = 0) ” 
  &&  “ (fill_addr_v = 0) ” 
  &&  “ ((k + digits0 ) < cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  (CharArray.full out (k + digits0 ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) ((base_digits (i) (10)))) )
  **  (CharArray.undef_seg out (k + digits0 ) cap )
.

Definition p015_string_sequence_entail_wit_11 := 
forall (n_pre: Z) (t_addr_v: Z) (digits_addr_v: Z) (fill_addr_v: Z) (cap: Z) (i: Z) (fill: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits_addr_v) ” 
  &&  “ (digits_addr_v = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (t_addr_v <= 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (fill_addr_v = 0) ” 
  &&  “ ((k + digits_addr_v ) < cap) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ”
  &&  ((( &( "t" ) )) # Int  |-> t_addr_v)
  **  ((( &( "digits" ) )) # Int  |-> digits_addr_v)
  **  ((( &( "fill" ) )) # Int  |-> fill_addr_v)
  **  (CharArray.full out (k + digits_addr_v ) (app ((app ((sequence_prefix (i))) ((cons (32) (nil))))) ((base_digits (i) (10)))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap )
|--
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= (k + digits_addr_v )) ” 
  &&  “ ((k + digits_addr_v ) < cap) ” 
  &&  “ (digits_addr_v = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ ((k + digits_addr_v ) = (Zlength ((sequence_prefix ((i + 1 )))))) ”
  &&  (CharArray.full out (k + digits_addr_v ) (sequence_prefix ((i + 1 ))) )
  **  (CharArray.undef_seg out (k + digits_addr_v ) cap )
.

Definition p015_string_sequence_entail_wit_12 := 
forall (n_pre: Z) (t0_2: Z) (digits0_2: Z) (j0_2: Z) (fill0_2: Z) (cap: Z) (i: Z) (k: Z) (out: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (digits0_2 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = (Zlength ((sequence_prefix ((i + 1 )))))) ”
  &&  ((( &( "t" ) )) # Int  |-> t0_2)
  **  ((( &( "digits" ) )) # Int  |-> digits0_2)
  **  ((( &( "j" ) )) # Int  |-> j0_2)
  **  ((( &( "fill" ) )) # Int  |-> fill0_2)
  **  (CharArray.full out k (sequence_prefix ((i + 1 ))) )
  **  (CharArray.undef_seg out k cap )
|--
  (“ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix ((i + 1 )))))) ”
  &&  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "fill" ) )) # Int  |->_)
  **  (CharArray.full out k (sequence_prefix ((i + 1 ))) )
  **  (CharArray.undef_seg out k cap ))
  ||
  (EX (fill0: Z)  (j0: Z)  (digits0: Z)  (t0: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix ((i + 1 )))))) ”
  &&  ((( &( "t" ) )) # Int  |-> t0)
  **  ((( &( "digits" ) )) # Int  |-> digits0)
  **  ((( &( "j" ) )) # Int  |-> j0)
  **  ((( &( "fill" ) )) # Int  |-> fill0)
  **  (CharArray.full out k (sequence_prefix ((i + 1 ))) )
  **  (CharArray.undef_seg out k cap ))
.

Definition p015_string_sequence_return_wit_1 := 
forall (n_pre: Z) (out: Z) (k_2: Z) (i: Z) (cap_2: Z) ,
  “ (i > n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap_2 = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < cap_2) ” 
  &&  “ (k_2 = (Zlength ((sequence_prefix (i))))) ”
  &&  (CharArray.full out (k_2 + 1 ) (app ((sequence_prefix (i))) ((cons (0) (nil)))) )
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

Definition p015_string_sequence_return_wit_2 := 
forall (n_pre: Z) (out: Z) (k_2: Z) (i: Z) (cap_2: Z) ,
  “ (i > n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap_2 = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < cap_2) ” 
  &&  “ (k_2 = (Zlength ((sequence_prefix (i))))) ”
  &&  (CharArray.full out (k_2 + 1 ) (app ((sequence_prefix (i))) ((cons (0) (nil)))) )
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
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k cap )
  **  (CharArray.full out k (sequence_prefix (i)) )
.

Definition p015_string_sequence_partial_solve_wit_4 := 
forall (n_pre: Z) (out: Z) (digits0: Z) (t0: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (t0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (0 <= t0) ” 
  &&  “ (0 <= digits0) ” 
  &&  “ (base_count_state i 10 t0 digits0 ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k cap )
  **  (CharArray.full out k (sequence_prefix (i)) )
.

Definition p015_string_sequence_partial_solve_wit_5 := 
forall (n_pre: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
  **  (CharArray.undef_seg out (k + j0 ) cap )
|--
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (((out + ((k + j0 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + j0 ) (k + j0 ) cap )
  **  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
.

Definition p015_string_sequence_partial_solve_wit_6 := 
forall (n_pre: Z) (out: Z) (j0: Z) (k: Z) (digits0: Z) (i: Z) (cap: Z) ,
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
  **  (CharArray.undef_seg out (k + j0 ) cap )
|--
  “ (j0 < digits0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (1 <= digits0) ” 
  &&  “ (digits0 = (Zlength ((base_digits (i) (10))))) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (0 <= j0) ” 
  &&  “ (j0 <= digits0) ” 
  &&  “ (0 <= (k + j0 )) ” 
  &&  “ ((k + j0 ) < cap) ”
  &&  (((out + ((k + j0 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + j0 ) (k + j0 ) cap )
  **  (CharArray.full out (k + j0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j0)))))) )
.

Definition p015_string_sequence_partial_solve_wit_7 := 
forall (n_pre: Z) (out: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (i > n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (i > n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k cap )
  **  (CharArray.full out k (sequence_prefix (i)) )
.

Definition p015_string_sequence_partial_solve_wit_8 := 
forall (n_pre: Z) (out: Z) (k: Z) (i: Z) (cap: Z) ,
  “ (i > n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (i > n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < cap) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k cap )
  **  (CharArray.full out k (sequence_prefix (i)) )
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
Axiom proof_of_p015_string_sequence_safety_wit_43 : p015_string_sequence_safety_wit_43.
Axiom proof_of_p015_string_sequence_safety_wit_44 : p015_string_sequence_safety_wit_44.
Axiom proof_of_p015_string_sequence_safety_wit_45 : p015_string_sequence_safety_wit_45.
Axiom proof_of_p015_string_sequence_safety_wit_46 : p015_string_sequence_safety_wit_46.
Axiom proof_of_p015_string_sequence_safety_wit_47 : p015_string_sequence_safety_wit_47.
Axiom proof_of_p015_string_sequence_safety_wit_48 : p015_string_sequence_safety_wit_48.
Axiom proof_of_p015_string_sequence_safety_wit_49 : p015_string_sequence_safety_wit_49.
Axiom proof_of_p015_string_sequence_safety_wit_50 : p015_string_sequence_safety_wit_50.
Axiom proof_of_p015_string_sequence_safety_wit_51 : p015_string_sequence_safety_wit_51.
Axiom proof_of_p015_string_sequence_safety_wit_52 : p015_string_sequence_safety_wit_52.
Axiom proof_of_p015_string_sequence_safety_wit_53 : p015_string_sequence_safety_wit_53.
Axiom proof_of_p015_string_sequence_safety_wit_54 : p015_string_sequence_safety_wit_54.
Axiom proof_of_p015_string_sequence_safety_wit_55 : p015_string_sequence_safety_wit_55.
Axiom proof_of_p015_string_sequence_safety_wit_56 : p015_string_sequence_safety_wit_56.
Axiom proof_of_p015_string_sequence_entail_wit_1 : p015_string_sequence_entail_wit_1.
Axiom proof_of_p015_string_sequence_entail_wit_2_1 : p015_string_sequence_entail_wit_2_1.
Axiom proof_of_p015_string_sequence_entail_wit_2_2 : p015_string_sequence_entail_wit_2_2.
Axiom proof_of_p015_string_sequence_entail_wit_3_1 : p015_string_sequence_entail_wit_3_1.
Axiom proof_of_p015_string_sequence_entail_wit_3_2 : p015_string_sequence_entail_wit_3_2.
Axiom proof_of_p015_string_sequence_entail_wit_4_1 : p015_string_sequence_entail_wit_4_1.
Axiom proof_of_p015_string_sequence_entail_wit_4_2 : p015_string_sequence_entail_wit_4_2.
Axiom proof_of_p015_string_sequence_entail_wit_5_1 : p015_string_sequence_entail_wit_5_1.
Axiom proof_of_p015_string_sequence_entail_wit_5_2 : p015_string_sequence_entail_wit_5_2.
Axiom proof_of_p015_string_sequence_entail_wit_6_1 : p015_string_sequence_entail_wit_6_1.
Axiom proof_of_p015_string_sequence_entail_wit_6_2 : p015_string_sequence_entail_wit_6_2.
Axiom proof_of_p015_string_sequence_entail_wit_7_1 : p015_string_sequence_entail_wit_7_1.
Axiom proof_of_p015_string_sequence_entail_wit_7_2 : p015_string_sequence_entail_wit_7_2.
Axiom proof_of_p015_string_sequence_entail_wit_8 : p015_string_sequence_entail_wit_8.
Axiom proof_of_p015_string_sequence_entail_wit_9 : p015_string_sequence_entail_wit_9.
Axiom proof_of_p015_string_sequence_entail_wit_10 : p015_string_sequence_entail_wit_10.
Axiom proof_of_p015_string_sequence_entail_wit_11 : p015_string_sequence_entail_wit_11.
Axiom proof_of_p015_string_sequence_entail_wit_12 : p015_string_sequence_entail_wit_12.
Axiom proof_of_p015_string_sequence_return_wit_1 : p015_string_sequence_return_wit_1.
Axiom proof_of_p015_string_sequence_return_wit_2 : p015_string_sequence_return_wit_2.
Axiom proof_of_p015_string_sequence_partial_solve_wit_1_pure : p015_string_sequence_partial_solve_wit_1_pure.
Axiom proof_of_p015_string_sequence_partial_solve_wit_1 : p015_string_sequence_partial_solve_wit_1.
Axiom proof_of_p015_string_sequence_partial_solve_wit_2 : p015_string_sequence_partial_solve_wit_2.
Axiom proof_of_p015_string_sequence_partial_solve_wit_3 : p015_string_sequence_partial_solve_wit_3.
Axiom proof_of_p015_string_sequence_partial_solve_wit_4 : p015_string_sequence_partial_solve_wit_4.
Axiom proof_of_p015_string_sequence_partial_solve_wit_5 : p015_string_sequence_partial_solve_wit_5.
Axiom proof_of_p015_string_sequence_partial_solve_wit_6 : p015_string_sequence_partial_solve_wit_6.
Axiom proof_of_p015_string_sequence_partial_solve_wit_7 : p015_string_sequence_partial_solve_wit_7.
Axiom proof_of_p015_string_sequence_partial_solve_wit_8 : p015_string_sequence_partial_solve_wit_8.

End VC_Correct.
