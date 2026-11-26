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

(*----- Function p103_rounded_avg -----*)

Definition p103_rounded_avg_safety_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre > m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "out_neg" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p103_rounded_avg_safety_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (CharArray.undef_full retval 3 )
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (CharArray.undef_full retval 3 )
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p103_rounded_avg_safety_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
  **  (CharArray.undef_seg retval 1 3 )
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_5 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
  **  (CharArray.undef_seg retval 1 3 )
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (49 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 49) ”
.

Definition p103_rounded_avg_safety_wit_6 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (CharArray.undef_seg retval (1 + 1 ) 3 )
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_7 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (CharArray.undef_seg retval (1 + 1 ) 3 )
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
  **  ((( &( "out_neg" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_8 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (((n_pre + m_pre ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_9 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ ((n_pre + m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + m_pre )) ”
.

Definition p103_rounded_avg_safety_wit_10 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_11 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "orig" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_12 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "orig" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_13 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "orig" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_14 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "orig" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "num" ) )) # Int  |-> ((n_pre + m_pre ) ÷ 2 ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_15 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (num = (avg_103 (n_pre) (m_pre)))) (PreH6 : (orig = num)) (PreH7 : (0 < num)) (PreH8 : (num < INT_MAX)) (PreH9 : (0 <= t)) (PreH10 : (0 <= digits)) (PreH11 : (digits < INT_MAX)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (binary_count_state num t digits )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_16 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_17 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_18 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_19 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_20 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_21 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_22 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre <= m_pre)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (num = (avg_103 (n_pre) (m_pre)))) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num < INT_MAX)) (PreH11 : (0 <= t)) (PreH12 : (0 <= digits)) (PreH13 : (digits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t digits )) ,
  (CharArray.undef_full retval (digits + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_23 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_24 := 
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p103_rounded_avg_safety_wit_24_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p103_rounded_avg_safety_wit_24_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p103_rounded_avg_safety_wit_25 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (out_l: (@list Z)) (num: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (t = 0)) (PreH9 : (i = (total + 1 ))) (PreH10 : (total = (Zlength ((binary_digits (orig)))))) (PreH11 : (0 <= digits)) (PreH12 : (digits <= total)) (PreH13 : (0 <= num)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num digits out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p103_rounded_avg_safety_wit_26 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (out_l: (@list Z)) (num: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (PreH1 : (num > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l)) = total)) (PreH16 : (binary_fill_full_state orig num digits out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((digits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits - 1 )) ”
.

Definition p103_rounded_avg_safety_wit_27 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (out_l: (@list Z)) (num: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (PreH1 : (num > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l)) = total)) (PreH16 : (binary_fill_full_state orig num digits out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p103_rounded_avg_safety_wit_28 := 
(
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
).

Definition p103_rounded_avg_safety_wit_28_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ”
.

Definition p103_rounded_avg_safety_wit_28_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
.

Definition p103_rounded_avg_safety_wit_29 := 
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_30 := 
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p103_rounded_avg_safety_wit_31 := 
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_safety_wit_32 := 
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (0 < num)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= digits)) (PreH14 : (digits < total)) (PreH15 : ((Zlength (out_l)) = total)) (PreH16 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  (CharArray.full out (total + 1 ) (replace_Znth (digits) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l) ((cons (0) ((@nil Z))))))) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p103_rounded_avg_safety_wit_33 := 
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (0 < num)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= digits)) (PreH14 : (digits < total)) (PreH15 : ((Zlength (out_l)) = total)) (PreH16 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  (CharArray.full out (total + 1 ) (replace_Znth (digits) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l) ((cons (0) ((@nil Z))))))) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p103_rounded_avg_entail_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  TT && emp 
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (((n_pre + m_pre ) ÷ 2 ) = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (((n_pre + m_pre ) ÷ 2 ) = ((n_pre + m_pre ) ÷ 2 )) ” 
  &&  “ (0 < ((n_pre + m_pre ) ÷ 2 )) ” 
  &&  “ (((n_pre + m_pre ) ÷ 2 ) < INT_MAX) ” 
  &&  “ (0 <= ((n_pre + m_pre ) ÷ 2 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (binary_count_state ((n_pre + m_pre ) ÷ 2 ) ((n_pre + m_pre ) ÷ 2 ) 0 ) ”
  &&  emp
) \/
(
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  TT && emp 
|--
  “ (binary_count_state ((n_pre + m_pre ) ÷ 2 ) ((n_pre + m_pre ) ÷ 2 ) 0 ) ” 
  &&  “ (0 <= ((n_pre + m_pre ) ÷ 2 )) ” 
  &&  “ (((n_pre + m_pre ) ÷ 2 ) < INT_MAX) ” 
  &&  “ (0 < ((n_pre + m_pre ) ÷ 2 )) ” 
  &&  “ (((n_pre + m_pre ) ÷ 2 ) = (avg_103 (n_pre) (m_pre))) ”
  &&  emp
).

Definition p103_rounded_avg_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  (binary_count_state ((n_pre + m_pre ) ÷ 2 ) ((n_pre + m_pre ) ÷ 2 ) 0 )
.

Definition p103_rounded_avg_entail_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  (0 <= ((n_pre + m_pre ) ÷ 2 ))
.

Definition p103_rounded_avg_entail_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  (((n_pre + m_pre ) ÷ 2 ) < INT_MAX)
.

Definition p103_rounded_avg_entail_wit_1_split_goal_4 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  (0 < ((n_pre + m_pre ) ÷ 2 ))
.

Definition p103_rounded_avg_entail_wit_1_split_goal_5 := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre <= m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  (((n_pre + m_pre ) ÷ 2 ) = (avg_103 (n_pre) (m_pre)))
.

Definition p103_rounded_avg_entail_wit_2 := 
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  TT && emp 
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num < INT_MAX) ” 
  &&  “ (0 <= (t ÷ 2 )) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ ((digits + 1 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (binary_count_state num (t ÷ 2 ) (digits + 1 ) ) ”
  &&  emp
) \/
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  TT && emp 
|--
  “ (binary_count_state orig (t ÷ 2 ) (digits + 1 ) ) ” 
  &&  “ ((digits + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (t ÷ 2 )) ”
  &&  emp
).

Definition p103_rounded_avg_entail_wit_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  (binary_count_state orig (t ÷ 2 ) (digits + 1 ) )
.

Definition p103_rounded_avg_entail_wit_2_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  ((digits + 1 ) < INT_MAX)
.

Definition p103_rounded_avg_entail_wit_2_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  (0 <= (t ÷ 2 ))
.

Definition p103_rounded_avg_entail_wit_3 := 
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre <= m_pre)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (num = (avg_103 (n_pre) (m_pre)))) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num < INT_MAX)) (PreH11 : (0 <= t)) (PreH12 : (0 <= digits)) (PreH13 : (digits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t digits )) ,
  (CharArray.undef_full retval (digits + 1 ) )
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num < INT_MAX) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = (Zlength ((binary_digits (num))))) ” 
  &&  “ (digits = digits) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (digits + 1 )) ”
  &&  (CharArray.full retval 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg retval 0 (digits + 1 ) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre <= m_pre)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (num = (avg_103 (n_pre) (m_pre)))) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num < INT_MAX)) (PreH11 : (0 <= t)) (PreH12 : (0 <= digits)) (PreH13 : (digits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t digits )) ,
  TT && emp 
|--
  “ (digits = (Zlength ((binary_digits (orig))))) ” 
  &&  “ ((repeat_Z (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition p103_rounded_avg_entail_wit_3_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre <= m_pre)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (num = (avg_103 (n_pre) (m_pre)))) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num < INT_MAX)) (PreH11 : (0 <= t)) (PreH12 : (0 <= digits)) (PreH13 : (digits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t digits )) ,
  (digits = (Zlength ((binary_digits (orig)))))
.

Definition p103_rounded_avg_entail_wit_3_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre <= m_pre)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (num = (avg_103 (n_pre) (m_pre)))) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num < INT_MAX)) (PreH11 : (0 <= t)) (PreH12 : (0 <= digits)) (PreH13 : (digits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t digits )) ,
  ((repeat_Z (0) (0)) = (@nil Z))
.

Definition p103_rounded_avg_entail_wit_4 := 
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
|--
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num < INT_MAX) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = (Zlength ((binary_digits (num))))) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  TT && emp 
|--
  “ ((app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) = (repeat_Z (0) ((i + 1 )))) ”
  &&  emp
).

Definition p103_rounded_avg_entail_wit_4_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  ((app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) = (repeat_Z (0) ((i + 1 ))))
.

Definition p103_rounded_avg_entail_wit_5 := 
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i > total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num < INT_MAX) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (num))))) ” 
  &&  “ (digits = total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state num num digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i > total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num < INT_MAX) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (num))))) ” 
  &&  “ (digits = total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state num num digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p103_rounded_avg_entail_wit_6 := 
(
forall (m_pre: Z) (n_pre: Z) (out_l_2: (@list Z)) (num: Z) (orig: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (num = (avg_103 (n_pre) (m_pre)))) (PreH6 : (orig = num)) (PreH7 : (0 < num)) (PreH8 : (num < INT_MAX)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : ((Zlength (out_l_2)) = total)) (PreH14 : (binary_fill_full_state num num digits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (orig = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < orig) ” 
  &&  “ (orig < INT_MAX) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= num) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state orig num digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (out_l_2: (@list Z)) (num: Z) (orig: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (num = (avg_103 (n_pre) (m_pre)))) (PreH6 : (orig = num)) (PreH7 : (0 < num)) (PreH8 : (num < INT_MAX)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : ((Zlength (out_l_2)) = total)) (PreH14 : (binary_fill_full_state num num digits out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((app (out_l_2) ((cons (0) ((@nil Z))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (0 <= (Zlength (out_l_2))) ” 
  &&  “ ((Zlength (out_l_2)) <= (Zlength ((binary_digits (num))))) ” 
  &&  “ (0 <= (avg_103 (n_pre) (m_pre))) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits (num))))) ” 
  &&  “ (binary_fill_full_state num (avg_103 (n_pre) (m_pre)) (Zlength (out_l_2)) out_l ) ”
  &&  emp
).

Definition p103_rounded_avg_entail_wit_7 := 
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (out_l_2: (@list Z)) (num: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (PreH1 : (num > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num digits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (orig = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < orig) ” 
  &&  “ (orig < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= (digits - 1 )) ” 
  &&  “ ((digits - 1 ) < total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state orig num ((digits - 1 ) + 1 ) out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (out_l_2: (@list Z)) (num: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (PreH1 : (num > 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num digits out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((app (out_l_2) ((cons (0) ((@nil Z))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (digits - 1 )) ” 
  &&  “ ((digits - 1 ) < (Zlength ((binary_digits (orig))))) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) num ((digits - 1 ) + 1 ) out_l ) ”
  &&  emp
).

Definition p103_rounded_avg_entail_wit_8 := 
(
forall (m_pre: Z) (n_pre: Z) (out_l_2: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (0 < num)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= digits)) (PreH14 : (digits < total)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num (digits + 1 ) out_l_2 )) ,
  (CharArray.full out (total + 1 ) (replace_Znth (digits) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l_2) ((cons (0) ((@nil Z))))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (orig = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < orig) ” 
  &&  “ (orig < INT_MAX) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state orig (num ÷ 2 ) digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (out_l_2: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (0 < num)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= digits)) (PreH14 : (digits < total)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num (digits + 1 ) out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((replace_Znth (digits) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l_2) ((cons (0) ((@nil Z))))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (digits <= (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (binary_fill_full_state (avg_103 (n_pre) (m_pre)) (num ÷ 2 ) digits out_l ) ”
  &&  emp
).

Definition p103_rounded_avg_return_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (out_l_2: (@list Z)) (num: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH7 : (0 < orig)) (PreH8 : (orig < INT_MAX)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num digits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_103_spec n_pre m_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (out: Z) (out_l_2: (@list Z)) (num: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (num <= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre <= m_pre)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH8 : (0 < orig)) (PreH9 : (orig < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= digits)) (PreH14 : (digits <= total)) (PreH15 : (0 <= num)) (PreH16 : ((Zlength (out_l_2)) = total)) (PreH17 : (binary_fill_full_state orig num digits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) < INT_MAX) ” 
  &&  “ (problem_103_spec n_pre m_pre out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p103_rounded_avg_return_wit_2 := 
(
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (CharArray.undef_seg retval ((1 + 1 ) + 1 ) 3 )
  **  (((retval + (2 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_103_spec n_pre m_pre out_l ) ”
  &&  (CharArray.full retval (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (((retval + (2 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) < INT_MAX) ” 
  &&  “ (problem_103_spec n_pre m_pre out_l ) ”
  &&  (CharArray.full retval ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p103_rounded_avg_partial_solve_wit_1_pure := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre > m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  ((( &( "out_neg" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (3 > 0) ”
.

Definition p103_rounded_avg_partial_solve_wit_1_aux := 
forall (m_pre: Z) (n_pre: Z) (PreH1 : (n_pre > m_pre)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (m_pre < INT_MAX)) (PreH6 : ((n_pre + m_pre ) < INT_MAX)) (PreH7 : (problem_103_pre n_pre m_pre )) ,
  TT && emp 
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
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (CharArray.undef_full retval 3 )
|--
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg retval 1 3 )
.

Definition p103_rounded_avg_partial_solve_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
  **  (CharArray.undef_seg retval 1 3 )
|--
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (((retval + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 1 3 )
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
.

Definition p103_rounded_avg_partial_solve_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre > m_pre)) (PreH3 : (0 < n_pre)) (PreH4 : (0 < m_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (m_pre < INT_MAX)) (PreH7 : ((n_pre + m_pre ) < INT_MAX)) (PreH8 : (problem_103_pre n_pre m_pre )) ,
  (CharArray.undef_seg retval (1 + 1 ) 3 )
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
|--
  “ (retval <> 0) ” 
  &&  “ (n_pre > m_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (m_pre < INT_MAX) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (problem_103_pre n_pre m_pre ) ”
  &&  (((retval + (2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval 2 (1 + 1 ) 3 )
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 49)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 45)
.

Definition p103_rounded_avg_partial_solve_wit_5_pure := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((digits + 1 ) > 0) ”
.

Definition p103_rounded_avg_partial_solve_wit_5_aux := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (total: Z) (digits: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (0 <= t)) (PreH11 : (0 <= digits)) (PreH12 : (digits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t digits )) ,
  TT && emp 
|--
  “ ((digits + 1 ) > 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (binary_count_state num t digits ) ”
  &&  emp
.

Definition p103_rounded_avg_partial_solve_wit_5 := p103_rounded_avg_partial_solve_wit_5_pure -> p103_rounded_avg_partial_solve_wit_5_aux.

Definition p103_rounded_avg_partial_solve_wit_6 := 
forall (m_pre: Z) (n_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (orig: Z) (num: Z) (PreH1 : (i <= total)) (PreH2 : (0 < n_pre)) (PreH3 : (0 < m_pre)) (PreH4 : (n_pre <= m_pre)) (PreH5 : ((n_pre + m_pre ) < INT_MAX)) (PreH6 : (num = (avg_103 (n_pre) (m_pre)))) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num < INT_MAX)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (digits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (i <= total) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (num = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num < INT_MAX) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = (Zlength ((binary_digits (num))))) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (total + 1 ) )
  **  (CharArray.full out i (repeat_Z (0) (i)) )
.

Definition p103_rounded_avg_partial_solve_wit_7 := 
forall (m_pre: Z) (n_pre: Z) (out_l: (@list Z)) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (0 < n_pre)) (PreH2 : (0 < m_pre)) (PreH3 : (n_pre <= m_pre)) (PreH4 : ((n_pre + m_pre ) < INT_MAX)) (PreH5 : (orig = (avg_103 (n_pre) (m_pre)))) (PreH6 : (0 < orig)) (PreH7 : (orig < INT_MAX)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= digits)) (PreH13 : (digits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (digits + 1 ) out_l )) ,
  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (total + 1 )) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (n_pre <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) < INT_MAX) ” 
  &&  “ (orig = (avg_103 (n_pre) (m_pre))) ” 
  &&  “ (0 < orig) ” 
  &&  “ (orig < INT_MAX) ” 
  &&  “ (0 < num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state orig num (digits + 1 ) out_l ) ”
  &&  (((out + (digits * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i out digits 0 (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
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
Axiom proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Axiom proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Axiom proof_of_p103_rounded_avg_entail_wit_3 : p103_rounded_avg_entail_wit_3.
Axiom proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Axiom proof_of_p103_rounded_avg_entail_wit_5 : p103_rounded_avg_entail_wit_5.
Axiom proof_of_p103_rounded_avg_entail_wit_6 : p103_rounded_avg_entail_wit_6.
Axiom proof_of_p103_rounded_avg_entail_wit_7 : p103_rounded_avg_entail_wit_7.
Axiom proof_of_p103_rounded_avg_entail_wit_8 : p103_rounded_avg_entail_wit_8.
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
