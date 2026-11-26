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
Require Import p103_rounded_avg.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function chars_initialize -----*)

Definition chars_initialize_safety_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (a_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Char  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (CharArray.undef_full a_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition chars_initialize_safety_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre (i + 1 ) (app ((repeat_Z (m_pre) (i))) ((cons (m_pre) (nil)))) )
  **  (CharArray.undef_seg a_pre (i + 1 ) n_pre )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "m" ) )) # Char  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition chars_initialize_entail_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (a_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.undef_full a_pre n_pre )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre 0 (repeat_Z (m_pre) (0)) )
  **  (CharArray.undef_seg a_pre 0 n_pre )
.

Definition chars_initialize_entail_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre (i + 1 ) (app ((repeat_Z (m_pre) (i))) ((cons (m_pre) (nil)))) )
  **  (CharArray.undef_seg a_pre (i + 1 ) n_pre )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre (i + 1 ) (repeat_Z (m_pre) ((i + 1 ))) )
  **  (CharArray.undef_seg a_pre (i + 1 ) n_pre )
.

Definition chars_initialize_return_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre i (repeat_Z (m_pre) (i)) )
  **  (CharArray.undef_seg a_pre i n_pre )
|--
  (CharArray.full a_pre n_pre (repeat_Z (m_pre) (n_pre)) )
.

Definition chars_initialize_partial_solve_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (a_pre: Z) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (CharArray.full a_pre i (repeat_Z (m_pre) (i)) )
  **  (CharArray.undef_seg a_pre i n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (((a_pre + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i a_pre i i n_pre )
  **  (CharArray.full a_pre i (repeat_Z (m_pre) (i)) )
.

(*----- Function p103_rounded_avg -----*)

Definition p103_rounded_avg_safety_wit_1 := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "out_neg" ) )) # Ptr  |->_)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p103_rounded_avg_safety_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_full retval 3 )
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_full retval 3 )
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p103_rounded_avg_safety_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 3 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_5 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 3 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (49 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 49) ”
.

Definition p103_rounded_avg_safety_wit_6 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 3 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_7 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 3 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_8 := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre <= m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (((n_pre + m_pre ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_9 := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre <= m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((n_pre + m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + m_pre )) ”
.

Definition p103_rounded_avg_safety_wit_10 := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre <= m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_11 := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre <= m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_12 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_13 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_14 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_15 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_16 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_17 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_18 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_19 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_20 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_21 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_22 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_23 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((digits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits - 1 )) ”
.

Definition p103_rounded_avg_safety_wit_24 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_25 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
.

Definition p103_rounded_avg_safety_wit_26 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_27 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p103_rounded_avg_safety_wit_28 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_29 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (replace_Znth ((digits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l) ((cons (0) (nil)))))) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_30 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (replace_Znth ((digits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l) ((cons (0) (nil)))))) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> (digits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_entail_wit_1 := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre <= m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) ((n_pre + m_pre ) ÷ 2 ) 0 ) ”
  &&  emp
.

Definition p103_rounded_avg_entail_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  emp
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) (t ÷ 2 ) (digits + 1 ) ) ”
  &&  emp
.

Definition p103_rounded_avg_entail_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  (CharArray.full retval (digits + 1 ) (repeat_Z (0) ((digits + 1 ))) )
|--
  EX (num: Z)  (out_l: (@list Z)) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  ((( &( "num" ) )) # Int  |-> num)
  **  (CharArray.full retval ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p103_rounded_avg_entail_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l_2: (@list Z)) (digits: Z) ,
  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l_2 ) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (replace_Znth ((digits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l_2) ((cons (0) (nil)))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < (digits - 1 )) ” 
  &&  “ ((digits - 1 ) <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) (num ÷ 2 ) (digits - 1 ) out_l ) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p103_rounded_avg_return_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l_2: (@list Z)) (digits: Z) ,
  “ (num <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l_2 ) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_103_spec n_pre m_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p103_rounded_avg_return_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_seg retval (2 + 1 ) 3 )
  **  (((retval + (2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_103_spec n_pre m_pre out_l ) ”
  &&  (CharArray.full retval (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p103_rounded_avg_partial_solve_wit_1_pure := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "out_neg" ) )) # Ptr  |->_)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (3 > 0) ”
.

Definition p103_rounded_avg_partial_solve_wit_1_aux := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  emp
|--
  “ (3 > 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  emp
.

Definition p103_rounded_avg_partial_solve_wit_1 := p103_rounded_avg_partial_solve_wit_1_pure -> p103_rounded_avg_partial_solve_wit_1_aux.

Definition p103_rounded_avg_partial_solve_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_full retval 3 )
|--
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 3 )
.

Definition p103_rounded_avg_partial_solve_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 3 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
|--
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 3 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
.

Definition p103_rounded_avg_partial_solve_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 3 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
|--
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (((retval + (2 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 2 (1 + 1 ) 3 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 45)
.

Definition p103_rounded_avg_partial_solve_wit_5_pure := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ ((digits + 1 ) > 0) ”
.

Definition p103_rounded_avg_partial_solve_wit_5_aux := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) ,
  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  emp
|--
  “ ((digits + 1 ) > 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  emp
.

Definition p103_rounded_avg_partial_solve_wit_5 := p103_rounded_avg_partial_solve_wit_5_pure -> p103_rounded_avg_partial_solve_wit_5_aux.

Definition p103_rounded_avg_partial_solve_wit_6_pure := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ ((digits + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (digits + 1 )) ”
.

Definition p103_rounded_avg_partial_solve_wit_6_aux := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
|--
  “ ((digits + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
.

Definition p103_rounded_avg_partial_solve_wit_6 := p103_rounded_avg_partial_solve_wit_6_pure -> p103_rounded_avg_partial_solve_wit_6_aux.

Definition p103_rounded_avg_partial_solve_wit_7 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n_pre) (m_pre))))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num digits out_l ) ”
  &&  (((out + ((digits - 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out (digits - 1 ) 0 ((Zlength ((binary_digits ((avg_103 (n_pre) (m_pre)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_chars_initialize_safety_wit_1 : chars_initialize_safety_wit_1.
Axiom proof_of_chars_initialize_safety_wit_2 : chars_initialize_safety_wit_2.
Axiom proof_of_chars_initialize_entail_wit_1 : chars_initialize_entail_wit_1.
Axiom proof_of_chars_initialize_entail_wit_2 : chars_initialize_entail_wit_2.
Axiom proof_of_chars_initialize_return_wit_1 : chars_initialize_return_wit_1.
Axiom proof_of_chars_initialize_partial_solve_wit_1 : chars_initialize_partial_solve_wit_1.
Axiom proof_of_p103_rounded_avg_safety_wit_1 : p103_rounded_avg_safety_wit_1.
Axiom proof_of_p103_rounded_avg_safety_wit_2 : p103_rounded_avg_safety_wit_2.
Axiom proof_of_p103_rounded_avg_safety_wit_3 : p103_rounded_avg_safety_wit_3.
Axiom proof_of_p103_rounded_avg_safety_wit_4 : p103_rounded_avg_safety_wit_4.
Axiom proof_of_p103_rounded_avg_safety_wit_5 : p103_rounded_avg_safety_wit_5.
Axiom proof_of_p103_rounded_avg_safety_wit_6 : p103_rounded_avg_safety_wit_6.
Axiom proof_of_p103_rounded_avg_safety_wit_7 : p103_rounded_avg_safety_wit_7.
Axiom proof_of_p103_rounded_avg_safety_wit_8 : p103_rounded_avg_safety_wit_8.
Axiom proof_of_p103_rounded_avg_safety_wit_9 : p103_rounded_avg_safety_wit_9.
Axiom proof_of_p103_rounded_avg_safety_wit_10 : p103_rounded_avg_safety_wit_10.
Axiom proof_of_p103_rounded_avg_safety_wit_11 : p103_rounded_avg_safety_wit_11.
Axiom proof_of_p103_rounded_avg_safety_wit_12 : p103_rounded_avg_safety_wit_12.
Axiom proof_of_p103_rounded_avg_safety_wit_13 : p103_rounded_avg_safety_wit_13.
Axiom proof_of_p103_rounded_avg_safety_wit_14 : p103_rounded_avg_safety_wit_14.
Axiom proof_of_p103_rounded_avg_safety_wit_15 : p103_rounded_avg_safety_wit_15.
Axiom proof_of_p103_rounded_avg_safety_wit_16 : p103_rounded_avg_safety_wit_16.
Axiom proof_of_p103_rounded_avg_safety_wit_17 : p103_rounded_avg_safety_wit_17.
Axiom proof_of_p103_rounded_avg_safety_wit_18 : p103_rounded_avg_safety_wit_18.
Axiom proof_of_p103_rounded_avg_safety_wit_19 : p103_rounded_avg_safety_wit_19.
Axiom proof_of_p103_rounded_avg_safety_wit_20 : p103_rounded_avg_safety_wit_20.
Axiom proof_of_p103_rounded_avg_safety_wit_21 : p103_rounded_avg_safety_wit_21.
Axiom proof_of_p103_rounded_avg_safety_wit_22 : p103_rounded_avg_safety_wit_22.
Axiom proof_of_p103_rounded_avg_safety_wit_23 : p103_rounded_avg_safety_wit_23.
Axiom proof_of_p103_rounded_avg_safety_wit_24 : p103_rounded_avg_safety_wit_24.
Axiom proof_of_p103_rounded_avg_safety_wit_25 : p103_rounded_avg_safety_wit_25.
Axiom proof_of_p103_rounded_avg_safety_wit_26 : p103_rounded_avg_safety_wit_26.
Axiom proof_of_p103_rounded_avg_safety_wit_27 : p103_rounded_avg_safety_wit_27.
Axiom proof_of_p103_rounded_avg_safety_wit_28 : p103_rounded_avg_safety_wit_28.
Axiom proof_of_p103_rounded_avg_safety_wit_29 : p103_rounded_avg_safety_wit_29.
Axiom proof_of_p103_rounded_avg_safety_wit_30 : p103_rounded_avg_safety_wit_30.
Axiom proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Axiom proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Axiom proof_of_p103_rounded_avg_entail_wit_3 : p103_rounded_avg_entail_wit_3.
Axiom proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Axiom proof_of_p103_rounded_avg_return_wit_1 : p103_rounded_avg_return_wit_1.
Axiom proof_of_p103_rounded_avg_return_wit_2 : p103_rounded_avg_return_wit_2.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_1_pure : p103_rounded_avg_partial_solve_wit_1_pure.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_1 : p103_rounded_avg_partial_solve_wit_1.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_2 : p103_rounded_avg_partial_solve_wit_2.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_3 : p103_rounded_avg_partial_solve_wit_3.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_4 : p103_rounded_avg_partial_solve_wit_4.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_5_pure : p103_rounded_avg_partial_solve_wit_5_pure.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_5 : p103_rounded_avg_partial_solve_wit_5.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_6_pure : p103_rounded_avg_partial_solve_wit_6_pure.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_6 : p103_rounded_avg_partial_solve_wit_6.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_7 : p103_rounded_avg_partial_solve_wit_7.

End VC_Correct.
