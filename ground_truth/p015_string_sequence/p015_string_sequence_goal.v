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
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH3 : (problem_15_pre n_pre )) (PreH4 : (sequence_output_bound n_pre )) ,
  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (((12 * (n_pre + 1 ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((12 * (n_pre + 1 ) ) + 1 )) ”
.

Definition p015_string_sequence_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH3 : (problem_15_pre n_pre )) (PreH4 : (sequence_output_bound n_pre )) ,
  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((12 * (n_pre + 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (12 * (n_pre + 1 ) )) ”
.

Definition p015_string_sequence_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH3 : (problem_15_pre n_pre )) (PreH4 : (sequence_output_bound n_pre )) ,
  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((n_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + 1 )) ”
.

Definition p015_string_sequence_safety_wit_4 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH3 : (problem_15_pre n_pre )) (PreH4 : (sequence_output_bound n_pre )) ,
  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (12 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 12) ”
.

Definition p015_string_sequence_safety_wit_5 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH3 : (problem_15_pre n_pre )) (PreH4 : (sequence_output_bound n_pre )) ,
  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_6 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH3 : (problem_15_pre n_pre )) (PreH4 : (sequence_output_bound n_pre )) ,
  ((( &( "cap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_7 := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((12 * (n_pre + 1 ) ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_8 := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "i" ) )) # Int  |-> 1)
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "i" ) )) # Int  |-> 1)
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "fill" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  ((( &( "fill" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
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
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH6 : (problem_15_pre n_pre )) (PreH7 : (sequence_output_bound n_pre )) (PreH8 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH9 : (t = 0)) (PreH10 : (0 <= digits)) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "t" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_18 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= n_pre)) (PreH6 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH7 : (problem_15_pre n_pre )) (PreH8 : (sequence_output_bound n_pre )) (PreH9 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH10 : (0 <= j)) (PreH11 : (fill = 0)) (PreH12 : (1 <= k)) (PreH13 : (k = (Zlength ((sequence_prefix (i)))))) (PreH14 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH15 : (base_count_state i 10 t digits )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_19 := 
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
) \/
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
).

Definition p015_string_sequence_safety_wit_19_split_goal_1 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((digits + 1 ) <= INT_MAX) ”
.

Definition p015_string_sequence_safety_wit_19_split_goal_2 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p015_string_sequence_safety_wit_20 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_21 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_22 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_23 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p015_string_sequence_safety_wit_24 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= k)) (PreH2 : (t <= 0)) (PreH3 : (1 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : (0 <= t)) (PreH6 : (0 <= digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k)) (PreH15 : (k = (Zlength ((sequence_prefix (i)))))) (PreH16 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 t digits )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p015_string_sequence_safety_wit_25 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= k)) (PreH2 : (t <= 0)) (PreH3 : (1 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : (0 <= t)) (PreH6 : (0 <= digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k)) (PreH15 : (k = (Zlength ((sequence_prefix (i)))))) (PreH16 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 t digits )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_26 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= k)) (PreH2 : (t <= 0)) (PreH3 : (1 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : (0 <= t)) (PreH6 : (0 <= digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k)) (PreH15 : (k = (Zlength ((sequence_prefix (i)))))) (PreH16 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 t digits )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_27 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (j < digits)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= j)) (PreH6 : (j <= digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (t = 0)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j)))))) )
  **  (CharArray.undef_seg out (k + j ) cap )
|--
  “ ((k + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + j )) ”
.

Definition p015_string_sequence_safety_wit_28 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (j < digits)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= j)) (PreH6 : (j <= digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (t = 0)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j)))))) )
  **  (CharArray.undef_seg out (k + j ) cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_29 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (0 <= (k + j ))) (PreH2 : (j < digits)) (PreH3 : (1 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (t = 0)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  (CharArray.full out ((k + j ) + 1 ) (app ((app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j))))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + j ) + 1 ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p015_string_sequence_safety_wit_30 := 
forall (n_pre: Z) (out: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= digits)) (PreH7 : ((t > 0) -> (0 < fill))) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (j = digits)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : (base_fill_full_state i 10 t fill digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_safety_wit_31 := 
forall (n_pre: Z) (out: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((fill - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (fill - 1 )) ”
.

Definition p015_string_sequence_safety_wit_32 := 
forall (n_pre: Z) (out: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p015_string_sequence_safety_wit_33 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((k + fill ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + fill )) ”
.

Definition p015_string_sequence_safety_wit_34 := 
(
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((48 + (t % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (t % ( 10 ) ) )) ”
) \/
(
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((48 + (t % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (t % ( 10 ) ) )) ”
).

Definition p015_string_sequence_safety_wit_34_split_goal_1 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((48 + (t % ( 10 ) ) ) <= INT_MAX) ”
.

Definition p015_string_sequence_safety_wit_34_split_goal_2 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((INT_MIN) <= (48 + (t % ( 10 ) ) )) ”
.

Definition p015_string_sequence_safety_wit_35 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_36 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p015_string_sequence_safety_wit_37 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_38 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (0 <= (k + digits ))) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill < digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (j = digits)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  (CharArray.full out (k + digits ) (replace_Znth ((k + fill )) ((signed_last_nbits ((48 + (t % ( 10 ) ) )) (8))) ((app ((sequence_prefix (i))) ((cons (32) (digits_l)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p015_string_sequence_safety_wit_39 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (0 <= (k + digits ))) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill < digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (j = digits)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  (CharArray.full out (k + digits ) (replace_Znth ((k + fill )) ((signed_last_nbits ((48 + (t % ( 10 ) ) )) (8))) ((app ((sequence_prefix (i))) ((cons (32) (digits_l)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p015_string_sequence_safety_wit_40 := 
forall (n_pre: Z) (out: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((k + digits ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + digits )) ”
.

Definition p015_string_sequence_safety_wit_41 := 
forall (n_pre: Z) (out: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> (k + digits ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p015_string_sequence_safety_wit_42 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (i: Z) (PreH1 : (i > n_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH6 : (problem_15_pre n_pre )) (PreH7 : (sequence_output_bound n_pre )) (PreH8 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH9 : (t = 0)) (PreH10 : (0 <= digits)) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p015_string_sequence_entail_wit_1 := 
(
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
|--
  “ (1 <= 1) ” 
  &&  “ (1 <= (n_pre + 1 )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 = (Zlength ((sequence_prefix (1))))) ” 
  &&  “ (((1 + (12 * ((n_pre - 1 ) + 1 ) ) ) + 1 ) <= ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < 1)) -> ((Znth (p) ((sequence_prefix (1))) (0)) <> 0)) ”
  &&  (CharArray.full retval 1 (sequence_prefix (1)) )
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
) \/
(
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  “ forall (p: Z) , (((0 <= p) /\ (p < 1)) -> ((Znth (p) ((sequence_prefix (1))) (0)) <> 0)) ” 
  &&  “ (1 = (Zlength ((sequence_prefix (1))))) ”
  &&  (CharArray.full retval 1 (sequence_prefix (1)) )
).

Definition p015_string_sequence_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  “ forall (p: Z) , (((0 <= p) /\ (p < 1)) -> ((Znth (p) ((sequence_prefix (1))) (0)) <> 0)) ”
.

Definition p015_string_sequence_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  “ (1 = (Zlength ((sequence_prefix (1))))) ”
.

Definition p015_string_sequence_entail_wit_1_split_goal_spatial := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  (CharArray.full retval 1 (sequence_prefix (1)) )
.

Definition p015_string_sequence_entail_wit_2 := 
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH6 : (problem_15_pre n_pre )) (PreH7 : (sequence_output_bound n_pre )) (PreH8 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH9 : (t = 0)) (PreH10 : (0 <= digits)) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (fill = 0) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 i 0 ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0)) ”
  &&  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
) \/
(
forall (n_pre: Z) (k: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH6 : (problem_15_pre n_pre )) (PreH7 : (sequence_output_bound n_pre )) (PreH8 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH9 : (t = 0)) (PreH10 : (0 <= digits)) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  TT && emp 
|--
  “ forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0)) ” 
  &&  “ (base_count_state i 10 i 0 ) ”
  &&  emp
).

Definition p015_string_sequence_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (k: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH6 : (problem_15_pre n_pre )) (PreH7 : (sequence_output_bound n_pre )) (PreH8 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH9 : (t = 0)) (PreH10 : (0 <= digits)) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))
.

Definition p015_string_sequence_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (k: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH6 : (problem_15_pre n_pre )) (PreH7 : (sequence_output_bound n_pre )) (PreH8 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH9 : (t = 0)) (PreH10 : (0 <= digits)) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  (base_count_state i 10 i 0 )
.

Definition p015_string_sequence_entail_wit_3 := 
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= (t ÷ 10 )) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (fill = 0) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 (t ÷ 10 ) (digits + 1 ) ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0)) ”
  &&  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
) \/
(
forall (n_pre: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  TT && emp 
|--
  “ (base_count_state i 10 (t ÷ 10 ) (digits + 1 ) ) ” 
  &&  “ (0 <= (t ÷ 10 )) ”
  &&  emp
).

Definition p015_string_sequence_entail_wit_3_split_goal_1 := 
forall (n_pre: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (base_count_state i 10 (t ÷ 10 ) (digits + 1 ) )
.

Definition p015_string_sequence_entail_wit_3_split_goal_2 := 
forall (n_pre: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (0 <= (t ÷ 10 ))
.

Definition p015_string_sequence_entail_wit_4 := 
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= k)) (PreH2 : (t <= 0)) (PreH3 : (1 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : (0 <= t)) (PreH6 : (0 <= digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k)) (PreH15 : (k = (Zlength ((sequence_prefix (i)))))) (PreH16 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 t digits )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) cap )
|--
  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (1 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ (((((k + 1 ) + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < (k + 1 ))) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (0)))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 0 ) cap )
) \/
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (t <= 0)) (PreH4 : (1 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (0 <= j)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k)) (PreH16 : (k = (Zlength ((sequence_prefix (i)))))) (PreH17 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 t digits )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
|--
  “ forall (p: Z) , (((0 <= p) /\ (p < (k + 1 ))) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0)) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ (((((k + 1 ) + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= ((12 * (n_pre + 1 ) ) + 1 )) ”
  &&  (CharArray.full out ((k + 1 ) + 0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (0)))))) )
).

Definition p015_string_sequence_entail_wit_4_split_goal_1 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (t <= 0)) (PreH4 : (1 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (0 <= j)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k)) (PreH16 : (k = (Zlength ((sequence_prefix (i)))))) (PreH17 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 t digits )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
|--
  “ forall (p: Z) , (((0 <= p) /\ (p < (k + 1 ))) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0)) ”
.

Definition p015_string_sequence_entail_wit_4_split_goal_2 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (t <= 0)) (PreH4 : (1 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (0 <= j)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k)) (PreH16 : (k = (Zlength ((sequence_prefix (i)))))) (PreH17 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 t digits )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
|--
  “ (base_count_state i 10 0 digits ) ”
.

Definition p015_string_sequence_entail_wit_4_split_goal_3 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (t <= 0)) (PreH4 : (1 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (0 <= j)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k)) (PreH16 : (k = (Zlength ((sequence_prefix (i)))))) (PreH17 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 t digits )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
|--
  “ (((((k + 1 ) + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= ((12 * (n_pre + 1 ) ) + 1 )) ”
.

Definition p015_string_sequence_entail_wit_4_split_goal_spatial := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (t <= 0)) (PreH4 : (1 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (0 <= j)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k)) (PreH16 : (k = (Zlength ((sequence_prefix (i)))))) (PreH17 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 t digits )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < k)) -> ((Znth (p_2) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k + 1 ) (app ((sequence_prefix (i))) ((cons (32) ((@nil Z))))) )
|--
  (CharArray.full out ((k + 1 ) + 0 ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (0)))))) )
.

Definition p015_string_sequence_entail_wit_5 := 
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (0 <= (k + j ))) (PreH2 : (j < digits)) (PreH3 : (1 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (t = 0)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  (CharArray.full out ((k + j ) + 1 ) (app ((app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j))))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + j ) + 1 ) cap )
|--
  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= digits) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0)) ”
  &&  (CharArray.full out (k + (j + 1 ) ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) ((j + 1 ))))))) )
  **  (CharArray.undef_seg out (k + (j + 1 ) ) cap )
) \/
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (0 <= ((k + j ) + 1 ))) (PreH2 : (0 <= (k + j ))) (PreH3 : (j < digits)) (PreH4 : (1 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= digits)) (PreH7 : (0 <= j)) (PreH8 : (j <= digits)) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (t = 0)) (PreH15 : (fill = 0)) (PreH16 : (1 <= k)) (PreH17 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH18 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH19 : (base_count_state i 10 0 digits )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  (CharArray.full out ((k + j ) + 1 ) (app ((app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j))))))) ((cons (0) ((@nil Z))))) )
|--
  (CharArray.full out (k + (j + 1 ) ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) ((j + 1 ))))))) )
).

Definition p015_string_sequence_entail_wit_5_split_goal_spatial := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (0 <= ((k + j ) + 1 ))) (PreH2 : (0 <= (k + j ))) (PreH3 : (j < digits)) (PreH4 : (1 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= digits)) (PreH7 : (0 <= j)) (PreH8 : (j <= digits)) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (t = 0)) (PreH15 : (fill = 0)) (PreH16 : (1 <= k)) (PreH17 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH18 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH19 : (base_count_state i 10 0 digits )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  (CharArray.full out ((k + j ) + 1 ) (app ((app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j))))))) ((cons (0) ((@nil Z))))) )
|--
  (CharArray.full out (k + (j + 1 ) ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) ((j + 1 ))))))) )
.

Definition p015_string_sequence_entail_wit_6 := 
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (j >= digits)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= j)) (PreH6 : (j <= digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (t = 0)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  (CharArray.full out (k + j ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j)))))) )
  **  (CharArray.undef_seg out (k + j ) cap )
|--
  EX (digits_l: (@list Z)) ,
  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= digits) ” 
  &&  “ ((i > 0) -> (0 < digits)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ (base_fill_full_state i 10 i digits digits_l ) ”
  &&  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
) \/
(
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (0 <= (k + j ))) (PreH2 : (j >= digits)) (PreH3 : (1 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= j)) (PreH7 : (j <= digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (t = 0)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  (CharArray.full out (k + j ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j)))))) )
|--
  EX (digits_l: (@list Z)) ,
  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= digits) ” 
  &&  “ ((i > 0) -> (0 < digits)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ (base_fill_full_state i 10 i digits digits_l ) ”
  &&  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
).

Definition p015_string_sequence_entail_wit_7 := 
(
forall (n_pre: Z) (out: Z) (digits_l_2: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l_2 )) ,
  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l_2)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  EX (digits_l: (@list Z)) ,
  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= (fill - 1 )) ” 
  &&  “ ((fill - 1 ) < digits) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ (base_fill_full_state i 10 t ((fill - 1 ) + 1 ) digits_l ) ”
  &&  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
) \/
(
forall (n_pre: Z) (digits_l_2: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t > 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l_2 )) ,
  TT && emp 
|--
  EX (digits_l: (@list Z)) ,
  “ ((app ((sequence_prefix (i))) ((cons (32) (digits_l_2)))) = (app ((sequence_prefix (i))) ((cons (32) (digits_l))))) ” 
  &&  “ (0 <= (fill - 1 )) ” 
  &&  “ ((fill - 1 ) < digits) ” 
  &&  “ (base_fill_full_state i 10 t ((fill - 1 ) + 1 ) digits_l ) ”
  &&  emp
).

Definition p015_string_sequence_entail_wit_8 := 
(
forall (n_pre: Z) (digits_l_2: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (0 <= (k + digits ))) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill < digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (j = digits)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : (base_fill_full_state i 10 t (fill + 1 ) digits_l_2 )) ,
  (CharArray.full out (k + digits ) (replace_Znth ((k + fill )) ((signed_last_nbits ((48 + (t % ( 10 ) ) )) (8))) ((app ((sequence_prefix (i))) ((cons (32) (digits_l_2)))))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  EX (digits_l: (@list Z)) ,
  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= (t ÷ 10 )) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (((t ÷ 10 ) > 0) -> (0 < fill)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ (base_fill_full_state i 10 (t ÷ 10 ) fill digits_l ) ”
  &&  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
) \/
(
forall (n_pre: Z) (digits_l_2: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (PreH1 : (0 <= (k + digits ))) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill < digits)) (PreH8 : (0 <= n_pre)) (PreH9 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH10 : (problem_15_pre n_pre )) (PreH11 : (sequence_output_bound n_pre )) (PreH12 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH13 : (j = digits)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : (base_fill_full_state i 10 t (fill + 1 ) digits_l_2 )) ,
  TT && emp 
|--
  EX (digits_l: (@list Z)) ,
  “ ((replace_Znth ((((Zlength ((sequence_prefix (i)))) + 1 ) + fill )) ((signed_last_nbits ((48 + (t % ( 10 ) ) )) (8))) ((app ((sequence_prefix (i))) ((cons (32) (digits_l_2)))))) = (app ((sequence_prefix (i))) ((cons (32) (digits_l))))) ” 
  &&  “ (0 <= (t ÷ 10 )) ” 
  &&  “ (fill <= digits) ” 
  &&  “ (((t ÷ 10 ) > 0) -> (0 < fill)) ” 
  &&  “ (base_fill_full_state i 10 (t ÷ 10 ) fill digits_l ) ”
  &&  emp
).

Definition p015_string_sequence_entail_wit_9 := 
(
forall (n_pre: Z) (out: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (fill = 0) ” 
  &&  “ (1 <= (k + digits )) ” 
  &&  “ ((k + digits ) = (Zlength ((sequence_prefix ((i + 1 )))))) ” 
  &&  “ ((((k + digits ) + (12 * ((n_pre - (i + 1 ) ) + 1 ) ) ) + 1 ) <= cap) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < (k + digits ))) -> ((Znth (p) ((sequence_prefix ((i + 1 )))) (0)) <> 0)) ”
  &&  (CharArray.full out (k + digits ) (sequence_prefix ((i + 1 ))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
) \/
(
forall (n_pre: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  TT && emp 
|--
  “ forall (p: Z) , (((0 <= p) /\ (p < (k + digits ))) -> ((Znth (p) ((sequence_prefix ((i + 1 )))) (0)) <> 0)) ” 
  &&  “ ((k + j ) = (Zlength ((sequence_prefix ((i + 1 )))))) ” 
  &&  “ (fill = 0) ” 
  &&  “ ((app ((sequence_prefix (i))) ((cons (32) (digits_l)))) = (sequence_prefix ((i + 1 )))) ”
  &&  emp
).

Definition p015_string_sequence_entail_wit_9_split_goal_1 := 
forall (n_pre: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  forall (p: Z) , (((0 <= p) /\ (p < (k + digits ))) -> ((Znth (p) ((sequence_prefix ((i + 1 )))) (0)) <> 0))
.

Definition p015_string_sequence_entail_wit_9_split_goal_2 := 
forall (n_pre: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  ((k + j ) = (Zlength ((sequence_prefix ((i + 1 ))))))
.

Definition p015_string_sequence_entail_wit_9_split_goal_3 := 
forall (n_pre: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  (fill = 0)
.

Definition p015_string_sequence_entail_wit_9_split_goal_4 := 
forall (n_pre: Z) (digits_l: (@list Z)) (k: Z) (j: Z) (cap: Z) (fill: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= fill)) (PreH7 : (fill <= digits)) (PreH8 : ((t > 0) -> (0 < fill))) (PreH9 : (0 <= n_pre)) (PreH10 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH11 : (problem_15_pre n_pre )) (PreH12 : (sequence_output_bound n_pre )) (PreH13 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH14 : (j = digits)) (PreH15 : (1 <= k)) (PreH16 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH17 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH18 : (base_count_state i 10 0 digits )) (PreH19 : (base_fill_full_state i 10 t fill digits_l )) ,
  ((app ((sequence_prefix (i))) ((cons (32) (digits_l)))) = (sequence_prefix ((i + 1 ))))
.

Definition p015_string_sequence_return_wit_1 := 
(
forall (n_pre: Z) (out: Z) (k_2: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap_2: Z) (i: Z) (PreH1 : (0 <= k_2)) (PreH2 : (i > n_pre)) (PreH3 : (1 <= i)) (PreH4 : (i <= (n_pre + 1 ))) (PreH5 : (0 <= n_pre)) (PreH6 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH7 : (problem_15_pre n_pre )) (PreH8 : (sequence_output_bound n_pre )) (PreH9 : (cap_2 = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH10 : (t = 0)) (PreH11 : (0 <= digits)) (PreH12 : (0 <= j)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k_2)) (PreH15 : (k_2 = (Zlength ((sequence_prefix (i)))))) (PreH16 : (((k_2 + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap_2)) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k_2)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k_2 + 1 ) (app ((sequence_prefix (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k_2 + 1 ) cap_2 )
|--
  EX (cap: Z)  (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (len = (Zlength (out_l))) ” 
  &&  “ (problem_15_spec n_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) cap )
) \/
(
forall (n_pre: Z) (out: Z) (k_2: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap_2: Z) (i: Z) (PreH1 : (0 <= (k_2 + 1 ))) (PreH2 : (0 <= k_2)) (PreH3 : (i > n_pre)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n_pre + 1 ))) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap_2 = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (t = 0)) (PreH12 : (0 <= digits)) (PreH13 : (0 <= j)) (PreH14 : (fill = 0)) (PreH15 : (1 <= k_2)) (PreH16 : (k_2 = (Zlength ((sequence_prefix (i)))))) (PreH17 : (((k_2 + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap_2)) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < k_2)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out (k_2 + 1 ) (app ((sequence_prefix (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k_2 + 1 ) cap_2 )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_15_spec n_pre out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((Zlength (out_l)) + 1 ) ((12 * (n_pre + 1 ) ) + 1 ) )
).

Definition p015_string_sequence_partial_solve_wit_1_pure := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH3 : (problem_15_pre n_pre )) (PreH4 : (sequence_output_bound n_pre )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "cap" ) )) # Int  |-> ((12 * (n_pre + 1 ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (((12 * (n_pre + 1 ) ) + 1 ) > 0) ”
.

Definition p015_string_sequence_partial_solve_wit_1_aux := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH3 : (problem_15_pre n_pre )) (PreH4 : (sequence_output_bound n_pre )) ,
  TT && emp 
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
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH4 : (problem_15_pre n_pre )) (PreH5 : (sequence_output_bound n_pre )) ,
  (CharArray.undef_full retval ((12 * (n_pre + 1 ) ) + 1 ) )
|--
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg retval 1 ((12 * (n_pre + 1 ) ) + 1 ) )
.

Definition p015_string_sequence_partial_solve_wit_3 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (cap: Z) (digits: Z) (t: Z) (i: Z) (PreH1 : (t <= 0)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= t)) (PreH5 : (0 <= digits)) (PreH6 : (0 <= n_pre)) (PreH7 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH8 : (problem_15_pre n_pre )) (PreH9 : (sequence_output_bound n_pre )) (PreH10 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 t digits )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= k) ” 
  &&  “ (t <= 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (fill = 0) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 t digits ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k cap )
  **  (CharArray.full out k (sequence_prefix (i)) )
.

Definition p015_string_sequence_partial_solve_wit_4 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (t: Z) (cap: Z) (j: Z) (digits: Z) (i: Z) (PreH1 : (j < digits)) (PreH2 : (1 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= j)) (PreH6 : (j <= digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (t = 0)) (PreH13 : (fill = 0)) (PreH14 : (1 <= k)) (PreH15 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH16 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH17 : (base_count_state i 10 0 digits )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0))) ,
  (CharArray.full out (k + j ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j)))))) )
  **  (CharArray.undef_seg out (k + j ) cap )
|--
  “ (0 <= (k + j )) ” 
  &&  “ (j < digits) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= digits) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (fill = 0) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((app ((sequence_prefix (i))) ((cons (32) ((@nil Z)))))) (0)) <> 0)) ”
  &&  (((out + ((k + j ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + j ) (k + j ) cap )
  **  (CharArray.full out (k + j ) (app ((sequence_prefix (i))) ((cons (32) ((repeat_Z (0) (j)))))) )
.

Definition p015_string_sequence_partial_solve_wit_5 := 
forall (n_pre: Z) (digits_l: (@list Z)) (i: Z) (t: Z) (digits: Z) (fill: Z) (cap: Z) (j: Z) (k: Z) (out: Z) (PreH1 : (1 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : (0 <= t)) (PreH4 : (0 <= digits)) (PreH5 : (0 <= fill)) (PreH6 : (fill < digits)) (PreH7 : (0 <= n_pre)) (PreH8 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH9 : (problem_15_pre n_pre )) (PreH10 : (sequence_output_bound n_pre )) (PreH11 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH12 : (j = digits)) (PreH13 : (1 <= k)) (PreH14 : (k = ((Zlength ((sequence_prefix (i)))) + 1 ))) (PreH15 : ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap)) (PreH16 : (base_count_state i 10 0 digits )) (PreH17 : (base_fill_full_state i 10 t (fill + 1 ) digits_l )) ,
  (CharArray.full out (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
|--
  “ (0 <= (k + digits )) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= fill) ” 
  &&  “ (fill < digits) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (j = digits) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = ((Zlength ((sequence_prefix (i)))) + 1 )) ” 
  &&  “ ((((k + digits ) + (12 * (n_pre - i ) ) ) + 1 ) <= cap) ” 
  &&  “ (base_count_state i 10 0 digits ) ” 
  &&  “ (base_fill_full_state i 10 t (fill + 1 ) digits_l ) ”
  &&  (((out + ((k + fill ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i out (k + fill ) 0 (k + digits ) (app ((sequence_prefix (i))) ((cons (32) (digits_l)))) )
  **  (CharArray.undef_seg out (k + digits ) cap )
.

Definition p015_string_sequence_partial_solve_wit_6 := 
forall (n_pre: Z) (out: Z) (k: Z) (fill: Z) (j: Z) (digits: Z) (t: Z) (cap: Z) (i: Z) (PreH1 : (i > n_pre)) (PreH2 : (1 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX)) (PreH6 : (problem_15_pre n_pre )) (PreH7 : (sequence_output_bound n_pre )) (PreH8 : (cap = ((12 * (n_pre + 1 ) ) + 1 ))) (PreH9 : (t = 0)) (PreH10 : (0 <= digits)) (PreH11 : (0 <= j)) (PreH12 : (fill = 0)) (PreH13 : (1 <= k)) (PreH14 : (k = (Zlength ((sequence_prefix (i)))))) (PreH15 : (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap)) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0))) ,
  (CharArray.full out k (sequence_prefix (i)) )
  **  (CharArray.undef_seg out k cap )
|--
  “ (0 <= k) ” 
  &&  “ (i > n_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (((12 * (n_pre + 1 ) ) + 1 ) < INT_MAX) ” 
  &&  “ (problem_15_pre n_pre ) ” 
  &&  “ (sequence_output_bound n_pre ) ” 
  &&  “ (cap = ((12 * (n_pre + 1 ) ) + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= j) ” 
  &&  “ (fill = 0) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k = (Zlength ((sequence_prefix (i))))) ” 
  &&  “ (((k + (12 * ((n_pre - i ) + 1 ) ) ) + 1 ) <= cap) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < k)) -> ((Znth (p) ((sequence_prefix (i))) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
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
Axiom proof_of_p015_string_sequence_entail_wit_1 : p015_string_sequence_entail_wit_1.
Axiom proof_of_p015_string_sequence_entail_wit_2 : p015_string_sequence_entail_wit_2.
Axiom proof_of_p015_string_sequence_entail_wit_3 : p015_string_sequence_entail_wit_3.
Axiom proof_of_p015_string_sequence_entail_wit_4 : p015_string_sequence_entail_wit_4.
Axiom proof_of_p015_string_sequence_entail_wit_5 : p015_string_sequence_entail_wit_5.
Axiom proof_of_p015_string_sequence_entail_wit_6 : p015_string_sequence_entail_wit_6.
Axiom proof_of_p015_string_sequence_entail_wit_7 : p015_string_sequence_entail_wit_7.
Axiom proof_of_p015_string_sequence_entail_wit_8 : p015_string_sequence_entail_wit_8.
Axiom proof_of_p015_string_sequence_entail_wit_9 : p015_string_sequence_entail_wit_9.
Axiom proof_of_p015_string_sequence_return_wit_1 : p015_string_sequence_return_wit_1.
Axiom proof_of_p015_string_sequence_partial_solve_wit_1_pure : p015_string_sequence_partial_solve_wit_1_pure.
Axiom proof_of_p015_string_sequence_partial_solve_wit_1 : p015_string_sequence_partial_solve_wit_1.
Axiom proof_of_p015_string_sequence_partial_solve_wit_2 : p015_string_sequence_partial_solve_wit_2.
Axiom proof_of_p015_string_sequence_partial_solve_wit_3 : p015_string_sequence_partial_solve_wit_3.
Axiom proof_of_p015_string_sequence_partial_solve_wit_4 : p015_string_sequence_partial_solve_wit_4.
Axiom proof_of_p015_string_sequence_partial_solve_wit_5 : p015_string_sequence_partial_solve_wit_5.
Axiom proof_of_p015_string_sequence_partial_solve_wit_6 : p015_string_sequence_partial_solve_wit_6.

End VC_Correct.
