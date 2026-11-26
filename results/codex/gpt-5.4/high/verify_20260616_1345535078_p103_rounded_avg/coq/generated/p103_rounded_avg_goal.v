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
Require Import p103_rounded_avg.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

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
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre <= m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_13 := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre <= m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_14 := 
forall (m_pre: Z) (n_pre: Z) ,
  “ (n_pre <= m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_15 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (num: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_16 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (num: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_17 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (num: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_18 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (num: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_19 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (num: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_20 := 
forall (n: Z) (m: Z) (num: Z) (total: Z) (i: Z) (out: Z) (digits: Z) (t: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (0 < (avg_103 (n) (m))) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (t = 0) ” 
  &&  “ (binary_count_state (avg_103 (n) (m)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_21 := 
forall (n: Z) (m: Z) (num: Z) (total: Z) (i: Z) (out: Z) (digits: Z) (t: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (0 < (avg_103 (n) (m))) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (t = 0) ” 
  &&  “ (binary_count_state (avg_103 (n) (m)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_22 := 
forall (n: Z) (m: Z) (num: Z) (digits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (digits = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_23 := 
forall (i: Z) (out: Z) (total: Z) (m: Z) (n: Z) ,
  “ (i <= total) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (1 <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((Zlength ((binary_digits ((avg_103 (n) (m)))))) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_24 := 
forall (i: Z) (out: Z) (total: Z) (m: Z) (n: Z) ,
  “ (i <= total) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (1 <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((Zlength ((binary_digits ((avg_103 (n) (m)))))) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_25 := 
forall (out: Z) (n: Z) (m: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (1 <= digits) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_26 := 
forall (digits: Z) (num: Z) (out: Z) (m: Z) (n: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (num = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_27 := 
forall (digits: Z) (num: Z) (out: Z) (m: Z) (n: Z) ,
  “ (num > 0) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (num = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ False ”
.

Definition p103_rounded_avg_safety_wit_28 := 
forall (out: Z) (n: Z) (m: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((digits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits - 1 )) ”
.

Definition p103_rounded_avg_safety_wit_29 := 
forall (out: Z) (n: Z) (m: Z) (num: Z) (out_l: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_30 := 
forall (out_l: (@list Z)) (out: Z) (num: Z) (digits: Z) (m: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
.

Definition p103_rounded_avg_safety_wit_31 := 
forall (out_l: (@list Z)) (out: Z) (num: Z) (digits: Z) (m: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_32 := 
forall (out_l: (@list Z)) (out: Z) (num: Z) (digits: Z) (m: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p103_rounded_avg_safety_wit_33 := 
forall (out_l: (@list Z)) (out: Z) (num: Z) (digits: Z) (m: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_34 := 
forall (out_l: (@list Z)) (out: Z) (num: Z) (digits: Z) (m: Z) (n: Z) ,
  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (replace_Znth (digits) ((48 + (num % ( 2 ) ) )) ((app (out_l) ((cons (0) (nil)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_35 := 
forall (out_l: (@list Z)) (out: Z) (num: Z) (digits: Z) (m: Z) (n: Z) ,
  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (replace_Znth (digits) ((48 + (num % ( 2 ) ) )) ((app (out_l) ((cons (0) (nil)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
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
  &&  emp
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (((n_pre + m_pre ) ÷ 2 ) = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (((n_pre + m_pre ) ÷ 2 ) = ((n_pre + m_pre ) ÷ 2 )) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  emp
.

Definition p103_rounded_avg_entail_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (n: Z) (m: Z) (num: Z) (digits: Z) (t: Z) (total: Z) (i: Z) (out: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (0 < (avg_103 (n) (m))) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (digits = 0) ” 
  &&  “ (t = num) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
.

Definition p103_rounded_avg_entail_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (num: Z) ,
  “ (t > 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  emp
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ (0 <= (t ÷ 2 )) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) (t ÷ 2 ) (digits + 1 ) ) ”
  &&  emp
.

Definition p103_rounded_avg_entail_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (t: Z) (digits: Z) (num: Z) ,
  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (0 <= t) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  emp
|--
  EX (out: Z)  (i: Z)  (total: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ” 
  &&  “ (0 < (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (t = 0) ” 
  &&  “ (binary_count_state (avg_103 (n_pre) (m_pre)) t digits ) ”
  &&  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
.

Definition p103_rounded_avg_entail_wit_5 := 
forall (n: Z) (m: Z) (num: Z) (total: Z) (i: Z) (out: Z) (digits: Z) (t: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (0 < (avg_103 (n) (m))) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (t = 0) ” 
  &&  “ (binary_count_state (avg_103 (n) (m)) t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (digits = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (digits = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (i = 0) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.undef_full retval ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
.

Definition p103_rounded_avg_entail_wit_6 := 
forall (n: Z) (m: Z) (num: Z) (digits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (digits = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (i = 0) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  (CharArray.undef_full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
|--
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (1 <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((Zlength ((binary_digits ((avg_103 (n) (m)))))) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ”
  &&  (CharArray.full out 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg out 0 ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
.

Definition p103_rounded_avg_entail_wit_7 := 
forall (i: Z) (out: Z) (total: Z) (m: Z) (n: Z) ,
  “ (i <= total) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (1 <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((Zlength ((binary_digits ((avg_103 (n) (m)))))) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
|--
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (1 <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((Zlength ((binary_digits ((avg_103 (n) (m)))))) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
.

Definition p103_rounded_avg_entail_wit_8 := 
forall (i: Z) (out: Z) (total: Z) (m: Z) (n: Z) ,
  “ (i > total) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (1 <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((Zlength ((binary_digits ((avg_103 (n) (m)))))) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ”
  &&  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
|--
  EX (digits: Z)  (num: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (digits = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app ((repeat_Z (0) ((Zlength ((binary_digits ((avg_103 (n) (m))))))))) ((cons (0) (nil)))) )
.

Definition p103_rounded_avg_entail_wit_9 := 
forall (n: Z) (m: Z) (num: Z) (digits: Z) (out: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (digits = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app ((repeat_Z (0) ((Zlength ((binary_digits ((avg_103 (n) (m))))))))) ((cons (0) (nil)))) )
|--
  (EX (out_l: (@list Z)) ,
  “ (1 <= digits) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) ))
  ||
  (“ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (num = 0) ”
  &&  emp)
.

Definition p103_rounded_avg_entail_wit_10 := 
forall (out: Z) (n: Z) (m: Z) (num: Z) (out_l_2: (@list Z)) (digits: Z) ,
  “ (num > 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l_2 ) ” 
  &&  “ ((Zlength (out_l_2)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= (digits - 1 )) ” 
  &&  “ ((digits - 1 ) < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num ((digits - 1 ) + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p103_rounded_avg_entail_wit_11 := 
forall (out_l_2: (@list Z)) (out: Z) (num: Z) (digits: Z) (m: Z) (n: Z) ,
  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l_2 ) ” 
  &&  “ ((Zlength (out_l_2)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (replace_Znth (digits) ((48 + (num % ( 2 ) ) )) ((app (out_l_2) ((cons (0) (nil)))))) )
|--
  (EX (out_l: (@list Z)) ,
  “ (1 <= digits) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) (num ÷ 2 ) digits out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) ))
  ||
  (“ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((num ÷ 2 ) = 0) ”
  &&  emp)
.

Definition p103_rounded_avg_entail_wit_12_1 := 
forall (out: Z) (n: Z) (m: Z) (num: Z) (out_l_2: (@list Z)) (digits: Z) ,
  “ (num <= 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l_2 ) ” 
  &&  “ ((Zlength (out_l_2)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (i: Z)  (total: Z)  (t: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (t = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (digits = 0) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p103_rounded_avg_entail_wit_12_2 := 
forall (digits: Z) (num: Z) (out: Z) (m: Z) (n: Z) ,
  “ (num <= 0) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (num = 0) ”
  &&  emp
|--
  EX (out_l: (@list Z))  (i: Z)  (total: Z)  (t: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (t = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (digits = 0) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p103_rounded_avg_return_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (out_l_2: (@list Z)) (n: Z) (m: Z) (t: Z) (num: Z) (digits: Z) (total: Z) (i: Z) (out: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (t = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (digits = 0) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num digits out_l_2 ) ” 
  &&  “ ((Zlength (out_l_2)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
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
forall (n: Z) (m: Z) (num: Z) (total: Z) (i: Z) (out: Z) (digits: Z) (t: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (0 < (avg_103 (n) (m))) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (t = 0) ” 
  &&  “ (binary_count_state (avg_103 (n) (m)) t digits ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((digits + 1 ) > 0) ”
.

Definition p103_rounded_avg_partial_solve_wit_5_aux := 
forall (n: Z) (m: Z) (num: Z) (total: Z) (i: Z) (out: Z) (digits: Z) (t: Z) ,
  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (0 < (avg_103 (n) (m))) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (t = 0) ” 
  &&  “ (binary_count_state (avg_103 (n) (m)) t digits ) ”
  &&  emp
|--
  “ ((digits + 1 ) > 0) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (0 < (avg_103 (n) (m))) ” 
  &&  “ (num = (avg_103 (n) (m))) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (t = 0) ” 
  &&  “ (binary_count_state (avg_103 (n) (m)) t digits ) ”
  &&  emp
.

Definition p103_rounded_avg_partial_solve_wit_5 := p103_rounded_avg_partial_solve_wit_5_pure -> p103_rounded_avg_partial_solve_wit_5_aux.

Definition p103_rounded_avg_partial_solve_wit_6 := 
forall (i: Z) (out: Z) (total: Z) (m: Z) (n: Z) ,
  “ (i <= total) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (1 <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((Zlength ((binary_digits ((avg_103 (n) (m)))))) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
|--
  “ (i <= total) ” 
  &&  “ (0 < n) ” 
  &&  “ (0 < m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((n + m ) < INT_MAX) ” 
  &&  “ (problem_103_pre n m ) ” 
  &&  “ (total = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (1 <= (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ ((Zlength ((binary_digits ((avg_103 (n) (m)))))) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) )
  **  (CharArray.full out i (repeat_Z (0) (i)) )
.

Definition p103_rounded_avg_partial_solve_wit_7 := 
forall (out_l: (@list Z)) (out: Z) (num: Z) (digits: Z) (m: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (CharArray.full out ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (num % ( 2 ) )) ” 
  &&  “ ((num % ( 2 ) ) < 2) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (Zlength ((binary_digits ((avg_103 (n) (m))))))) ” 
  &&  “ (0 <= (48 + (num % ( 2 ) ) )) ” 
  &&  “ ((48 + (num % ( 2 ) ) ) <= 127) ” 
  &&  “ (binary_fill_full_state (avg_103 (n) (m)) num (digits + 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits ((avg_103 (n) (m))))))) ”
  &&  (((out + (digits * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out digits 0 ((Zlength ((binary_digits ((avg_103 (n) (m)))))) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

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
Axiom proof_of_p103_rounded_avg_safety_wit_31 : p103_rounded_avg_safety_wit_31.
Axiom proof_of_p103_rounded_avg_safety_wit_32 : p103_rounded_avg_safety_wit_32.
Axiom proof_of_p103_rounded_avg_safety_wit_33 : p103_rounded_avg_safety_wit_33.
Axiom proof_of_p103_rounded_avg_safety_wit_34 : p103_rounded_avg_safety_wit_34.
Axiom proof_of_p103_rounded_avg_safety_wit_35 : p103_rounded_avg_safety_wit_35.
Axiom proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Axiom proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Axiom proof_of_p103_rounded_avg_entail_wit_3 : p103_rounded_avg_entail_wit_3.
Axiom proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Axiom proof_of_p103_rounded_avg_entail_wit_5 : p103_rounded_avg_entail_wit_5.
Axiom proof_of_p103_rounded_avg_entail_wit_6 : p103_rounded_avg_entail_wit_6.
Axiom proof_of_p103_rounded_avg_entail_wit_7 : p103_rounded_avg_entail_wit_7.
Axiom proof_of_p103_rounded_avg_entail_wit_8 : p103_rounded_avg_entail_wit_8.
Axiom proof_of_p103_rounded_avg_entail_wit_9 : p103_rounded_avg_entail_wit_9.
Axiom proof_of_p103_rounded_avg_entail_wit_10 : p103_rounded_avg_entail_wit_10.
Axiom proof_of_p103_rounded_avg_entail_wit_11 : p103_rounded_avg_entail_wit_11.
Axiom proof_of_p103_rounded_avg_entail_wit_12_1 : p103_rounded_avg_entail_wit_12_1.
Axiom proof_of_p103_rounded_avg_entail_wit_12_2 : p103_rounded_avg_entail_wit_12_2.
Axiom proof_of_p103_rounded_avg_return_wit_1 : p103_rounded_avg_return_wit_1.
Axiom proof_of_p103_rounded_avg_return_wit_2 : p103_rounded_avg_return_wit_2.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_1_pure : p103_rounded_avg_partial_solve_wit_1_pure.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_1 : p103_rounded_avg_partial_solve_wit_1.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_2 : p103_rounded_avg_partial_solve_wit_2.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_3 : p103_rounded_avg_partial_solve_wit_3.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_4 : p103_rounded_avg_partial_solve_wit_4.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_5_pure : p103_rounded_avg_partial_solve_wit_5_pure.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_5 : p103_rounded_avg_partial_solve_wit_5.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_6 : p103_rounded_avg_partial_solve_wit_6.
Axiom proof_of_p103_rounded_avg_partial_solve_wit_7 : p103_rounded_avg_partial_solve_wit_7.

End VC_Correct.
