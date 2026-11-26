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
Require Import SimpleC.StdLib.string_lib.
Require Import p125_split_words.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function decimal_len -----*)

Definition decimal_len_safety_wit_1 := 
forall (value_pre: Z) (PreH1 : (0 <= value_pre)) (PreH2 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (1000000000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition decimal_len_safety_wit_2 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 1000000000)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition decimal_len_safety_wit_3 := 
forall (value_pre: Z) (PreH1 : (value_pre < 1000000000)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (100000000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100000000) ”
.

Definition decimal_len_safety_wit_4 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 100000000)) (PreH2 : (value_pre < 1000000000)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (9 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 9) ”
.

Definition decimal_len_safety_wit_5 := 
forall (value_pre: Z) (PreH1 : (value_pre < 100000000)) (PreH2 : (value_pre < 1000000000)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (10000000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10000000) ”
.

Definition decimal_len_safety_wit_6 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 10000000)) (PreH2 : (value_pre < 100000000)) (PreH3 : (value_pre < 1000000000)) (PreH4 : (0 <= value_pre)) (PreH5 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition decimal_len_safety_wit_7 := 
forall (value_pre: Z) (PreH1 : (value_pre < 10000000)) (PreH2 : (value_pre < 100000000)) (PreH3 : (value_pre < 1000000000)) (PreH4 : (0 <= value_pre)) (PreH5 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (1000000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition decimal_len_safety_wit_8 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 1000000)) (PreH2 : (value_pre < 10000000)) (PreH3 : (value_pre < 100000000)) (PreH4 : (value_pre < 1000000000)) (PreH5 : (0 <= value_pre)) (PreH6 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition decimal_len_safety_wit_9 := 
forall (value_pre: Z) (PreH1 : (value_pre < 1000000)) (PreH2 : (value_pre < 10000000)) (PreH3 : (value_pre < 100000000)) (PreH4 : (value_pre < 1000000000)) (PreH5 : (0 <= value_pre)) (PreH6 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (100000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100000) ”
.

Definition decimal_len_safety_wit_10 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 100000)) (PreH2 : (value_pre < 1000000)) (PreH3 : (value_pre < 10000000)) (PreH4 : (value_pre < 100000000)) (PreH5 : (value_pre < 1000000000)) (PreH6 : (0 <= value_pre)) (PreH7 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition decimal_len_safety_wit_11 := 
forall (value_pre: Z) (PreH1 : (value_pre < 100000)) (PreH2 : (value_pre < 1000000)) (PreH3 : (value_pre < 10000000)) (PreH4 : (value_pre < 100000000)) (PreH5 : (value_pre < 1000000000)) (PreH6 : (0 <= value_pre)) (PreH7 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (10000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10000) ”
.

Definition decimal_len_safety_wit_12 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 10000)) (PreH2 : (value_pre < 100000)) (PreH3 : (value_pre < 1000000)) (PreH4 : (value_pre < 10000000)) (PreH5 : (value_pre < 100000000)) (PreH6 : (value_pre < 1000000000)) (PreH7 : (0 <= value_pre)) (PreH8 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition decimal_len_safety_wit_13 := 
forall (value_pre: Z) (PreH1 : (value_pre < 10000)) (PreH2 : (value_pre < 100000)) (PreH3 : (value_pre < 1000000)) (PreH4 : (value_pre < 10000000)) (PreH5 : (value_pre < 100000000)) (PreH6 : (value_pre < 1000000000)) (PreH7 : (0 <= value_pre)) (PreH8 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (1000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition decimal_len_safety_wit_14 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 1000)) (PreH2 : (value_pre < 10000)) (PreH3 : (value_pre < 100000)) (PreH4 : (value_pre < 1000000)) (PreH5 : (value_pre < 10000000)) (PreH6 : (value_pre < 100000000)) (PreH7 : (value_pre < 1000000000)) (PreH8 : (0 <= value_pre)) (PreH9 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition decimal_len_safety_wit_15 := 
forall (value_pre: Z) (PreH1 : (value_pre < 1000)) (PreH2 : (value_pre < 10000)) (PreH3 : (value_pre < 100000)) (PreH4 : (value_pre < 1000000)) (PreH5 : (value_pre < 10000000)) (PreH6 : (value_pre < 100000000)) (PreH7 : (value_pre < 1000000000)) (PreH8 : (0 <= value_pre)) (PreH9 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition decimal_len_safety_wit_16 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 100)) (PreH2 : (value_pre < 1000)) (PreH3 : (value_pre < 10000)) (PreH4 : (value_pre < 100000)) (PreH5 : (value_pre < 1000000)) (PreH6 : (value_pre < 10000000)) (PreH7 : (value_pre < 100000000)) (PreH8 : (value_pre < 1000000000)) (PreH9 : (0 <= value_pre)) (PreH10 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition decimal_len_safety_wit_17 := 
forall (value_pre: Z) (PreH1 : (value_pre < 100)) (PreH2 : (value_pre < 1000)) (PreH3 : (value_pre < 10000)) (PreH4 : (value_pre < 100000)) (PreH5 : (value_pre < 1000000)) (PreH6 : (value_pre < 10000000)) (PreH7 : (value_pre < 100000000)) (PreH8 : (value_pre < 1000000000)) (PreH9 : (0 <= value_pre)) (PreH10 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition decimal_len_safety_wit_18 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 10)) (PreH2 : (value_pre < 100)) (PreH3 : (value_pre < 1000)) (PreH4 : (value_pre < 10000)) (PreH5 : (value_pre < 100000)) (PreH6 : (value_pre < 1000000)) (PreH7 : (value_pre < 10000000)) (PreH8 : (value_pre < 100000000)) (PreH9 : (value_pre < 1000000000)) (PreH10 : (0 <= value_pre)) (PreH11 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition decimal_len_safety_wit_19 := 
forall (value_pre: Z) (PreH1 : (value_pre < 10)) (PreH2 : (value_pre < 100)) (PreH3 : (value_pre < 1000)) (PreH4 : (value_pre < 10000)) (PreH5 : (value_pre < 100000)) (PreH6 : (value_pre < 1000000)) (PreH7 : (value_pre < 10000000)) (PreH8 : (value_pre < 100000000)) (PreH9 : (value_pre < 1000000000)) (PreH10 : (0 <= value_pre)) (PreH11 : (value_pre < INT_MAX)) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition decimal_len_return_wit_1 := 
forall (value_pre: Z) (PreH1 : (value_pre < 10)) (PreH2 : (value_pre < 100)) (PreH3 : (value_pre < 1000)) (PreH4 : (value_pre < 10000)) (PreH5 : (value_pre < 100000)) (PreH6 : (value_pre < 1000000)) (PreH7 : (value_pre < 10000000)) (PreH8 : (value_pre < 100000000)) (PreH9 : (value_pre < 1000000000)) (PreH10 : (0 <= value_pre)) (PreH11 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 1) ” 
  &&  “ (1 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_2 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 10)) (PreH2 : (value_pre < 100)) (PreH3 : (value_pre < 1000)) (PreH4 : (value_pre < 10000)) (PreH5 : (value_pre < 100000)) (PreH6 : (value_pre < 1000000)) (PreH7 : (value_pre < 10000000)) (PreH8 : (value_pre < 100000000)) (PreH9 : (value_pre < 1000000000)) (PreH10 : (0 <= value_pre)) (PreH11 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 2) ” 
  &&  “ (2 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_3 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 100)) (PreH2 : (value_pre < 1000)) (PreH3 : (value_pre < 10000)) (PreH4 : (value_pre < 100000)) (PreH5 : (value_pre < 1000000)) (PreH6 : (value_pre < 10000000)) (PreH7 : (value_pre < 100000000)) (PreH8 : (value_pre < 1000000000)) (PreH9 : (0 <= value_pre)) (PreH10 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 3) ” 
  &&  “ (3 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_4 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 1000)) (PreH2 : (value_pre < 10000)) (PreH3 : (value_pre < 100000)) (PreH4 : (value_pre < 1000000)) (PreH5 : (value_pre < 10000000)) (PreH6 : (value_pre < 100000000)) (PreH7 : (value_pre < 1000000000)) (PreH8 : (0 <= value_pre)) (PreH9 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 4) ” 
  &&  “ (4 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_5 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 10000)) (PreH2 : (value_pre < 100000)) (PreH3 : (value_pre < 1000000)) (PreH4 : (value_pre < 10000000)) (PreH5 : (value_pre < 100000000)) (PreH6 : (value_pre < 1000000000)) (PreH7 : (0 <= value_pre)) (PreH8 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 5) ” 
  &&  “ (5 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_6 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 100000)) (PreH2 : (value_pre < 1000000)) (PreH3 : (value_pre < 10000000)) (PreH4 : (value_pre < 100000000)) (PreH5 : (value_pre < 1000000000)) (PreH6 : (0 <= value_pre)) (PreH7 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 6) ” 
  &&  “ (6 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_7 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 1000000)) (PreH2 : (value_pre < 10000000)) (PreH3 : (value_pre < 100000000)) (PreH4 : (value_pre < 1000000000)) (PreH5 : (0 <= value_pre)) (PreH6 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 7) ” 
  &&  “ (7 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_8 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 10000000)) (PreH2 : (value_pre < 100000000)) (PreH3 : (value_pre < 1000000000)) (PreH4 : (0 <= value_pre)) (PreH5 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 8) ” 
  &&  “ (8 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_9 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 100000000)) (PreH2 : (value_pre < 1000000000)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 9) ” 
  &&  “ (9 < INT_MAX) ”
  &&  emp
.

Definition decimal_len_return_wit_10 := 
forall (value_pre: Z) (PreH1 : (value_pre >= 1000000000)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 10) ” 
  &&  “ (10 < INT_MAX) ”
  &&  emp
.

(*----- Function write_decimal -----*)

Definition write_decimal_safety_wit_1 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (PreH1 : (0 <= value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (1 <= digits_pre)) (PreH4 : (digits_pre < INT_MAX)) ,
  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "tmp" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  (CharArray.undef_full buf_pre (digits_pre + 1 ) )
|--
  “ ((digits_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits_pre - 1 )) ”
.

Definition write_decimal_safety_wit_2 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (PreH1 : (0 <= value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (1 <= digits_pre)) (PreH4 : (digits_pre < INT_MAX)) ,
  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "tmp" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  (CharArray.undef_full buf_pre (digits_pre + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition write_decimal_safety_wit_3 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (0 <= value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (1 <= digits_pre)) (PreH4 : (digits_pre < INT_MAX)) (PreH5 : (0 <= tmp)) (PreH6 : (0 <= (pos + 1 ))) (PreH7 : ((pos + 1 ) <= digits_pre)) (PreH8 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_decimal_safety_wit_4 := 
(
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos >= 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ ((48 + (tmp % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (tmp % ( 10 ) ) )) ”
) \/
(
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos >= 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ ((48 + (tmp % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (tmp % ( 10 ) ) )) ”
).

Definition write_decimal_safety_wit_4_split_goal_1 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos >= 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ ((48 + (tmp % ( 10 ) ) ) <= INT_MAX) ”
.

Definition write_decimal_safety_wit_4_split_goal_2 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos >= 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ ((INT_MIN) <= (48 + (tmp % ( 10 ) ) )) ”
.

Definition write_decimal_safety_wit_5 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos >= 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition write_decimal_safety_wit_6 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos >= 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition write_decimal_safety_wit_7 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos >= 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition write_decimal_safety_wit_8 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (0 <= (digits_pre - (pos + 1 ) ))) (PreH2 : (pos >= 0)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (1 <= digits_pre)) (PreH6 : (digits_pre < INT_MAX)) (PreH7 : (0 <= tmp)) (PreH8 : (0 <= (pos + 1 ))) (PreH9 : ((pos + 1 ) <= digits_pre)) (PreH10 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  (((buf_pre + (pos * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8)))
  **  (CharArray.undef_missing_i buf_pre pos 0 (pos + 1 ) )
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ ((tmp <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition write_decimal_safety_wit_9 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (0 <= (digits_pre - (pos + 1 ) ))) (PreH2 : (pos >= 0)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (1 <= digits_pre)) (PreH6 : (digits_pre < INT_MAX)) (PreH7 : (0 <= tmp)) (PreH8 : (0 <= (pos + 1 ))) (PreH9 : ((pos + 1 ) <= digits_pre)) (PreH10 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  (((buf_pre + (pos * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8)))
  **  (CharArray.undef_missing_i buf_pre pos 0 (pos + 1 ) )
  **  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition write_decimal_safety_wit_10 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (0 <= (digits_pre - (pos + 1 ) ))) (PreH2 : (pos >= 0)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (1 <= digits_pre)) (PreH6 : (digits_pre < INT_MAX)) (PreH7 : (0 <= tmp)) (PreH8 : (0 <= (pos + 1 ))) (PreH9 : ((pos + 1 ) <= digits_pre)) (PreH10 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  (((buf_pre + (pos * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8)))
  **  (CharArray.undef_missing_i buf_pre pos 0 (pos + 1 ) )
  **  ((( &( "tmp" ) )) # Int  |-> (tmp ÷ 10 ))
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ ((pos - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos - 1 )) ”
.

Definition write_decimal_safety_wit_11 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos < 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  ((( &( "tmp" ) )) # Int  |-> tmp)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "buf" ) )) # Ptr  |-> buf_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "digits" ) )) # Int  |-> digits_pre)
  **  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_decimal_entail_wit_1 := 
(
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (PreH1 : (0 <= value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (1 <= digits_pre)) (PreH4 : (digits_pre < INT_MAX)) ,
  (CharArray.undef_full buf_pre (digits_pre + 1 ) )
|--
  EX (done: (@list Z)) ,
  “ (0 <= value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (1 <= digits_pre) ” 
  &&  “ (digits_pre < INT_MAX) ” 
  &&  “ (0 <= value_pre) ” 
  &&  “ (0 <= ((digits_pre - 1 ) + 1 )) ” 
  &&  “ (((digits_pre - 1 ) + 1 ) <= digits_pre) ” 
  &&  “ (decimal_write_state_125 value_pre value_pre (digits_pre - 1 ) digits_pre done ) ”
  &&  (CharArray.undef_seg buf_pre 0 ((digits_pre - 1 ) + 1 ) )
  **  (CharArray.full (buf_pre + (((digits_pre - 1 ) + 1 ) * sizeof(CHAR) ) ) (digits_pre - ((digits_pre - 1 ) + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
) \/
(
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (PreH1 : (0 <= value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (1 <= digits_pre)) (PreH4 : (digits_pre < INT_MAX)) ,
  (CharArray.undef_full buf_pre (digits_pre + 1 ) )
|--
  “ (decimal_write_state_125 value_pre value_pre (digits_pre - 1 ) digits_pre (@nil Z) ) ”
  &&  (CharArray.undef_full buf_pre ((digits_pre - 1 ) + 1 ) )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
).

Definition write_decimal_entail_wit_1_split_goal_1 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (PreH1 : (0 <= value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (1 <= digits_pre)) (PreH4 : (digits_pre < INT_MAX)) ,
  (CharArray.undef_full buf_pre (digits_pre + 1 ) )
|--
  “ (decimal_write_state_125 value_pre value_pre (digits_pre - 1 ) digits_pre (@nil Z) ) ”
.

Definition write_decimal_entail_wit_1_split_goal_spatial := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (PreH1 : (0 <= value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (1 <= digits_pre)) (PreH4 : (digits_pre < INT_MAX)) ,
  (CharArray.undef_full buf_pre (digits_pre + 1 ) )
|--
  (CharArray.undef_full buf_pre ((digits_pre - 1 ) + 1 ) )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
.

Definition write_decimal_entail_wit_2 := 
(
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done_2: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (0 <= (digits_pre - (pos + 1 ) ))) (PreH2 : (pos >= 0)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (1 <= digits_pre)) (PreH6 : (digits_pre < INT_MAX)) (PreH7 : (0 <= tmp)) (PreH8 : (0 <= (pos + 1 ))) (PreH9 : ((pos + 1 ) <= digits_pre)) (PreH10 : (decimal_write_state_125 value_pre tmp pos digits_pre done_2 )) ,
  (((buf_pre + (pos * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8)))
  **  (CharArray.undef_missing_i buf_pre pos 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done_2 )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  EX (done: (@list Z)) ,
  “ (0 <= value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (1 <= digits_pre) ” 
  &&  “ (digits_pre < INT_MAX) ” 
  &&  “ (0 <= (tmp ÷ 10 )) ” 
  &&  “ (0 <= ((pos - 1 ) + 1 )) ” 
  &&  “ (((pos - 1 ) + 1 ) <= digits_pre) ” 
  &&  “ (decimal_write_state_125 value_pre (tmp ÷ 10 ) (pos - 1 ) digits_pre done ) ”
  &&  (CharArray.undef_seg buf_pre 0 ((pos - 1 ) + 1 ) )
  **  (CharArray.full (buf_pre + (((pos - 1 ) + 1 ) * sizeof(CHAR) ) ) (digits_pre - ((pos - 1 ) + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
) \/
(
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done_2: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (0 <= (digits_pre - (pos + 1 ) ))) (PreH2 : (pos >= 0)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (1 <= digits_pre)) (PreH6 : (digits_pre < INT_MAX)) (PreH7 : (0 <= tmp)) (PreH8 : (0 <= (pos + 1 ))) (PreH9 : ((pos + 1 ) <= digits_pre)) (PreH10 : (decimal_write_state_125 value_pre tmp pos digits_pre done_2 )) ,
  (((buf_pre + (pos * sizeof(CHAR) ) )) # Char  |-> (signed_last_nbits ((48 + (tmp % ( 10 ) ) )) (8)))
  **  (CharArray.undef_missing_i buf_pre pos 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done_2 )
|--
  EX (done: (@list Z)) ,
  “ (0 <= value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (1 <= digits_pre) ” 
  &&  “ (digits_pre < INT_MAX) ” 
  &&  “ (0 <= (tmp ÷ 10 )) ” 
  &&  “ (0 <= ((pos - 1 ) + 1 )) ” 
  &&  “ (((pos - 1 ) + 1 ) <= digits_pre) ” 
  &&  “ (decimal_write_state_125 value_pre (tmp ÷ 10 ) (pos - 1 ) digits_pre done ) ”
  &&  (CharArray.undef_full buf_pre ((pos - 1 ) + 1 ) )
  **  (CharArray.full (buf_pre + (((pos - 1 ) + 1 ) * sizeof(CHAR) ) ) (digits_pre - ((pos - 1 ) + 1 ) ) done )
).

Definition write_decimal_return_wit_1 := 
(
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (0 <= (digits_pre - (pos + 1 ) ))) (PreH2 : (pos < 0)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (1 <= digits_pre)) (PreH6 : (digits_pre < INT_MAX)) (PreH7 : (0 <= tmp)) (PreH8 : (0 <= (pos + 1 ))) (PreH9 : ((pos + 1 ) <= digits_pre)) (PreH10 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  (CharArray.undef_seg buf_pre (digits_pre + 1 ) (digits_pre + 1 ) )
  **  (((buf_pre + (digits_pre * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (out_l)) = digits_pre) ”
  &&  (CharArray.full buf_pre (digits_pre + 1 ) (c_string (out_l)) )
) \/
(
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (0 <= (digits_pre - (pos + 1 ) ))) (PreH2 : (pos < 0)) (PreH3 : (0 <= value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (1 <= digits_pre)) (PreH6 : (digits_pre < INT_MAX)) (PreH7 : (0 <= tmp)) (PreH8 : (0 <= (pos + 1 ))) (PreH9 : ((pos + 1 ) <= digits_pre)) (PreH10 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  (((buf_pre + (digits_pre * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (out_l)) = digits_pre) ”
  &&  (CharArray.full buf_pre (digits_pre + 1 ) (c_string (out_l)) )
).

Definition write_decimal_partial_solve_wit_1 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos >= 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ (0 <= (digits_pre - (pos + 1 ) )) ” 
  &&  “ (pos >= 0) ” 
  &&  “ (0 <= value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (1 <= digits_pre) ” 
  &&  “ (digits_pre < INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= (pos + 1 )) ” 
  &&  “ ((pos + 1 ) <= digits_pre) ” 
  &&  “ (decimal_write_state_125 value_pre tmp pos digits_pre done ) ”
  &&  (((buf_pre + (pos * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i buf_pre pos 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
.

Definition write_decimal_partial_solve_wit_2 := 
forall (digits_pre: Z) (value_pre: Z) (buf_pre: Z) (done: (@list Z)) (pos: Z) (tmp: Z) (PreH1 : (pos < 0)) (PreH2 : (0 <= value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (1 <= digits_pre)) (PreH5 : (digits_pre < INT_MAX)) (PreH6 : (0 <= tmp)) (PreH7 : (0 <= (pos + 1 ))) (PreH8 : ((pos + 1 ) <= digits_pre)) (PreH9 : (decimal_write_state_125 value_pre tmp pos digits_pre done )) ,
  (CharArray.undef_seg buf_pre 0 (pos + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
  **  (CharArray.undef_seg buf_pre digits_pre (digits_pre + 1 ) )
|--
  “ (0 <= (digits_pre - (pos + 1 ) )) ” 
  &&  “ (pos < 0) ” 
  &&  “ (0 <= value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (1 <= digits_pre) ” 
  &&  “ (digits_pre < INT_MAX) ” 
  &&  “ (0 <= tmp) ” 
  &&  “ (0 <= (pos + 1 )) ” 
  &&  “ ((pos + 1 ) <= digits_pre) ” 
  &&  “ (decimal_write_state_125 value_pre tmp pos digits_pre done ) ”
  &&  (((buf_pre + (digits_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i buf_pre digits_pre digits_pre (digits_pre + 1 ) )
  **  (CharArray.full (buf_pre + ((pos + 1 ) * sizeof(CHAR) ) ) (digits_pre - (pos + 1 ) ) done )
.

(*----- Function split_words -----*)

Definition split_words_safety_wit_1 := 
forall (txt_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_split_words_input_125 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_125_pre_z str_l )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  (store_string txt_pre str_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_2 := 
forall (txt_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_split_words_input_125 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_125_pre_z str_l )) ,
  ((( &( "data" ) )) # Ptr  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  (store_string txt_pre str_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_3 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str_l)))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_split_words_input_125 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_125_pre_z str_l )) ,
  ((( &( "space_hit" ) )) # Ptr  |->_)
  **  (store_string txt_pre str_l )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition split_words_safety_wit_4 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_split_words_input_125 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_125_pre_z str_l )) ,
  ((( &( "comma_hit" ) )) # Ptr  |->_)
  **  (store_string txt_pre str_l )
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (44 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 44) ”
.

Definition split_words_safety_wit_5 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH3 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH4 : (retval = (string_length (str_l)))) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_split_words_input_125 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_125_pre_z str_l )) ,
  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_6 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH3 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH4 : (retval = (string_length (str_l)))) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_split_words_input_125 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_125_pre_z str_l )) ,
  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition split_words_safety_wit_7 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH3 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH4 : (retval = (string_length (str_l)))) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_split_words_input_125 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_125_pre_z str_l )) ,
  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_8 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_5 <> 0)) (PreH2 : (retval_4 <> 0)) (PreH3 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH4 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH5 : (retval = (string_length (str_l)))) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_split_words_input_125 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_9 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH5 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH6 : (retval = (string_length (str_l)))) (PreH7 : (0 <= ((string_length (str_l)) + 1 ))) (PreH8 : (valid_string str_l )) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_split_words_input_125 str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_10 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH5 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH6 : (retval = (string_length (str_l)))) (PreH7 : (0 <= ((string_length (str_l)) + 1 ))) (PreH8 : (valid_string str_l )) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_split_words_input_125 str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (problem_125_pre_z str_l )) ,
  ((( &( "sep" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_11 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "sep" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ False ”
.

Definition split_words_safety_wit_12 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "sep" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition split_words_safety_wit_13 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "sep" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_14 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "sep" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ False ”
.

Definition split_words_safety_wit_15 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "sep" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (44 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 44) ”
.

Definition split_words_safety_wit_16 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "sep" ) )) # Int  |-> 32)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition split_words_safety_wit_17 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "sep" ) )) # Int  |-> 32)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_18 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "sep" ) )) # Int  |-> 44)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition split_words_safety_wit_19 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "sep" ) )) # Int  |-> 44)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_20 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 32)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_21 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 44)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_22 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 32)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_23 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 44)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_24 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 32)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_25 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 44)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_26 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 32)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_27 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 44)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_28 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 32)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_29 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "sep" ) )) # Int  |-> 44)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_30 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_31 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (start = (-1))) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size <= (n + 1 ))) (PreH16 : ((Zlength (output_rows)) = out_size)) (PreH17 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_32 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= (n + 1 ))) (PreH18 : ((Zlength (output_rows)) = out_size)) (PreH19 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ False ”
.

Definition split_words_safety_wit_33 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (start = (-1))) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ False ”
.

Definition split_words_safety_wit_34 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= (n + 1 ))) (PreH18 : ((Zlength (output_rows)) = out_size)) (PreH19 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition split_words_safety_wit_35 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= (n + 1 ))) (PreH18 : ((Zlength (output_rows)) = out_size)) (PreH19 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition split_words_safety_wit_36 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= (n + 1 ))) (PreH18 : ((Zlength (output_rows)) = out_size)) (PreH19 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_37 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start <= i)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= i)) (PreH19 : (out_size <= (n + 1 ))) (PreH20 : ((Zlength (output_rows)) = out_size)) (PreH21 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_38 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (len = (i - start ))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= n)) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) (PreH19 : (w <> 0)) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition split_words_safety_wit_39 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (len = (i - start ))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= n)) (PreH18 : ((Zlength (output_rows)) = out_size)) (PreH19 : ((Zlength (output_ptrs)) = out_size)) (PreH20 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition split_words_safety_wit_40 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < i)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size <= n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((Zlength (output_rows)) = out_size)) (PreH15 : ((Zlength (output_ptrs)) = out_size)) (PreH16 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (i)) )
  **  (CharArray.undef_seg w len (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_41 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < i)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size <= n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((Zlength (output_rows)) = out_size)) (PreH15 : ((Zlength (output_ptrs)) = out_size)) (PreH16 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (i)) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition split_words_safety_wit_42 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < i)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size <= n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((Zlength (output_rows)) = out_size)) (PreH15 : ((Zlength (output_ptrs)) = out_size)) (PreH16 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (i)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition split_words_safety_wit_43 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < i)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size <= n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((Zlength (output_rows)) = out_size)) (PreH15 : ((Zlength (output_ptrs)) = out_size)) (PreH16 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (i)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_44 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> sep_v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_45 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> sep_v)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (start = (-1))) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size <= (n + 1 ))) (PreH16 : ((Zlength (output_rows)) = out_size)) (PreH17 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_46 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= (n + 1 ))) (PreH18 : ((Zlength (output_rows)) = out_size)) (PreH19 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ False ”
.

Definition split_words_safety_wit_47 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (start = (-1))) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ False ”
.

Definition split_words_safety_wit_48 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < i)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size <= n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((Zlength (output_rows)) = out_size)) (PreH15 : ((Zlength (output_ptrs)) = out_size)) (PreH16 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (i)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition split_words_safety_wit_49 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (start = (-1))) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition split_words_safety_wit_50 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (start = (-1))) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition split_words_safety_wit_51 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= (n + 1 ))) (PreH18 : ((Zlength (output_rows)) = out_size)) (PreH19 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition split_words_safety_wit_52 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((-1) <= start)) (PreH10 : (start <= i)) (PreH11 : (0 <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size <= (n + 1 ))) (PreH16 : ((Zlength (output_rows)) = out_size)) (PreH17 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_53 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((-1) <= start)) (PreH10 : (start <= i)) (PreH11 : (start = (-1))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size <= (n + 1 ))) (PreH15 : ((Zlength (output_rows)) = out_size)) (PreH16 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_54 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ False ”
.

Definition split_words_safety_wit_55 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (start = (-1))) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size <= (n + 1 ))) (PreH16 : ((Zlength (output_rows)) = out_size)) (PreH17 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ False ”
.

Definition split_words_safety_wit_56 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (len_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition split_words_safety_wit_57 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
.

Definition split_words_safety_wit_58 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (w_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_59 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start <= i)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (out_size <= (n + 1 ))) (PreH19 : ((Zlength (output_rows)) = out_size)) (PreH20 : ((Zlength (output_ptrs)) = out_size)) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_60 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (len = (n - start ))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : ((Zlength (output_rows)) = out_size)) (PreH15 : ((Zlength (output_ptrs)) = out_size)) (PreH16 : (w <> 0)) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition split_words_safety_wit_61 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (ch_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (len = (n - start ))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : ((Zlength (output_rows)) = out_size)) (PreH16 : ((Zlength (output_ptrs)) = out_size)) (PreH17 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition split_words_safety_wit_62 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < n)) (PreH3 : (0 <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (len = (n - start ))) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (output_rows)) = out_size)) (PreH12 : ((Zlength (output_ptrs)) = out_size)) (PreH13 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (n)) )
  **  (CharArray.undef_seg w len (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_63 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < n)) (PreH3 : (0 <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (len = (n - start ))) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (output_rows)) = out_size)) (PreH12 : ((Zlength (output_ptrs)) = out_size)) (PreH13 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (n)) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition split_words_safety_wit_64 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < n)) (PreH3 : (0 <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (len = (n - start ))) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (output_rows)) = out_size)) (PreH12 : ((Zlength (output_ptrs)) = out_size)) (PreH13 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (n)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition split_words_safety_wit_65 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (space_hit_v: Z) (comma_hit_v: Z) (ch_v: Z) (sep_v: Z) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < n)) (PreH3 : (0 <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (len = (n - start ))) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (output_rows)) = out_size)) (PreH12 : ((Zlength (output_ptrs)) = out_size)) (PreH13 : (w <> 0)) ,
  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "sep" ) )) # Int  |-> sep_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (n)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_66 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_67 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_68 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_69 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (retval_5 <> 0)) (PreH4 : (retval_4 <> 0)) (PreH5 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  (PtrArray.undef_full retval_5 (retval + 1 ) )
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_5)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> retval_5)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_70 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition split_words_safety_wit_71 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= i)) (PreH12 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition split_words_safety_wit_72 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (((Znth i (c_string (str_l)) 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition split_words_safety_wit_73 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition split_words_safety_wit_74 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_75 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) = 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition split_words_safety_wit_76 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) = 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_77 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) = 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition split_words_safety_wit_78 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) > 122)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition split_words_safety_wit_79 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) < 97)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= i)) (PreH12 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition split_words_safety_wit_80 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) <> 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition split_words_safety_wit_81 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (1 <= retval)) (PreH2 : (retval < INT_MAX)) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition split_words_safety_wit_82 := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (1 <= retval)) (PreH2 : (retval < INT_MAX)) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_safety_wit_83 := 
forall (str_l: (@list Z)) (txt: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (retval_2: Z) (out_l: (@list Z)) (PreH1 : ((Zlength (out_l)) = retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (1 <= retval)) (PreH4 : (retval < INT_MAX)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (i >= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (CharArray.full retval_2 (retval + 1 ) (c_string (out_l)) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> retval_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_words_safety_wit_84 := 
forall (str_l: (@list Z)) (txt: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (retval_2: Z) (out_l: (@list Z)) (PreH1 : (0 <= (retval + 1 ))) (PreH2 : ((Zlength (out_l)) = retval)) (PreH3 : (retval_2 <> 0)) (PreH4 : (1 <= retval)) (PreH5 : (retval < INT_MAX)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (i >= n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= n)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_missing_i data 0 0 (n + 1 ) )
  **  (CharArray.full retval_2 (retval + 1 ) (c_string (out_l)) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> retval_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition split_words_entail_wit_1_1 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_4: Z) (retval_5: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (strchr_result str_l 44 retval_5 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_4 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) <= 0) ” 
  &&  “ (0 <= (-1)) ” 
  &&  “ ((-1) < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) <= 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
.

Definition split_words_entail_wit_1_2 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_4: Z) (retval_5: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_4 = 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 = 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (strchr_result str_l 44 retval_5 txt_pre )) (PreH7 : (strchr_result str_l 32 retval_4 txt_pre )) (PreH8 : (retval = (string_length (str_l)))) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (valid_string str_l )) (PreH11 : (all_ascii str_l )) (PreH12 : (valid_split_words_input_125 str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) <= 0) ” 
  &&  “ (0 <= (-1)) ” 
  &&  “ ((-1) < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) <= 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
.

Definition split_words_entail_wit_2 := 
(
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start <= i)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= i)) (PreH19 : (out_size <= (n + 1 ))) (PreH20 : ((Zlength (output_rows_2)) = out_size)) (PreH21 : ((Zlength (output_ptrs_2)) = out_size)) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (retval <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full retval 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (sep_v: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start <= i)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= i)) (PreH19 : (out_size <= (n + 1 ))) (PreH20 : ((Zlength (output_rows_2)) = out_size)) (PreH21 : ((Zlength (output_ptrs_2)) = out_size)) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = out_size) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows )
).

Definition split_words_entail_wit_3 := 
(
forall (str_l: (@list Z)) (txt: Z) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (len = (i - start ))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= n)) (PreH18 : ((Zlength (output_rows_2)) = out_size)) (PreH19 : ((Zlength (output_ptrs_2)) = out_size)) (PreH20 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (sublist (start) ((start + (k + 1 ) )) (str_l)) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (len = (i - start ))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= n)) (PreH18 : ((Zlength (output_rows_2)) = out_size)) (PreH19 : ((Zlength (output_ptrs_2)) = out_size)) (PreH20 : (w <> 0)) ,
  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (sublist (start) ((start + (k + 1 ) )) (str_l))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (split_words_rows_heap_125 output_ptrs_2 output_rows )
).

Definition split_words_entail_wit_4 := 
(
forall (str_l: (@list Z)) (txt: Z) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (len = (i - start ))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= n)) (PreH17 : ((Zlength (output_rows_2)) = out_size)) (PreH18 : ((Zlength (output_ptrs_2)) = out_size)) (PreH19 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (i)) )
  **  (CharArray.undef_seg w len (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (len = (i - start ))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= n)) (PreH18 : ((Zlength (output_rows_2)) = out_size)) (PreH19 : ((Zlength (output_ptrs_2)) = out_size)) (PreH20 : (w <> 0)) ,
  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (split_words_rows_heap_125 output_ptrs_2 output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (i)) )
).

Definition split_words_entail_wit_5 := 
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (0 <= start)) (PreH4 : (start < i)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (len = (i - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size <= n)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : ((Zlength (output_rows_2)) = out_size)) (PreH17 : ((Zlength (output_ptrs_2)) = out_size)) (PreH18 : (w <> 0)) ,
  (CharArray.full w (len + 1 ) (app ((word_payload_125 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (i)) )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (0 <= start)) (PreH4 : (start < i)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (len = (i - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size <= n)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : ((Zlength (output_rows_2)) = out_size)) (PreH17 : ((Zlength (output_ptrs_2)) = out_size)) (PreH18 : (w <> 0)) ,
  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((app ((word_payload_125 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) = (word_row_125 (str_l) (start) (i))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (split_words_rows_heap_125 output_ptrs_2 output_rows )
).

Definition split_words_entail_wit_6_1 := 
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < i)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size <= n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((Zlength (output_rows_2)) = out_size)) (PreH15 : ((Zlength (output_ptrs_2)) = out_size)) (PreH16 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (i)) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) <= (i + 1 )) ” 
  &&  “ (0 <= (-1)) ” 
  &&  “ ((-1) < (i + 1 )) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = (out_size + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (out_size + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) <= (i + 1 )) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = (out_size + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (out_size + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
.

Definition split_words_entail_wit_6_2 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (start = (-1))) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows_2)) = out_size)) (PreH18 : ((Zlength (output_ptrs_2)) = out_size)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= (i + 1 )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= (i + 1 )) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
.

Definition split_words_entail_wit_6_3 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (start = (-1))) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows_2)) = out_size)) (PreH18 : ((Zlength (output_ptrs_2)) = out_size)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i <= (i + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i <= (i + 1 )) ” 
  &&  “ (i = (-1)) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
.

Definition split_words_entail_wit_6_4 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= (n + 1 ))) (PreH18 : ((Zlength (output_rows_2)) = out_size)) (PreH19 : ((Zlength (output_ptrs_2)) = out_size)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= (i + 1 )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= (i + 1 )) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows ))
.

Definition split_words_entail_wit_7 := 
(
forall (str_l: (@list Z)) (txt: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start <= i)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (out_size <= (n + 1 ))) (PreH19 : ((Zlength (output_rows_2)) = out_size)) (PreH20 : ((Zlength (output_ptrs_2)) = out_size)) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (retval <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full retval 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 ((n - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start <= i)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (out_size <= (n + 1 ))) (PreH19 : ((Zlength (output_rows_2)) = out_size)) (PreH20 : ((Zlength (output_ptrs_2)) = out_size)) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = out_size) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows )
).

Definition split_words_entail_wit_8 := 
(
forall (str_l: (@list Z)) (txt: Z) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (len = (n - start ))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : ((Zlength (output_rows_2)) = out_size)) (PreH16 : ((Zlength (output_ptrs_2)) = out_size)) (PreH17 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (sublist (start) ((start + (k + 1 ) )) (str_l)) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (len = (n - start ))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : ((Zlength (output_rows_2)) = out_size)) (PreH16 : ((Zlength (output_ptrs_2)) = out_size)) (PreH17 : (w <> 0)) ,
  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (sublist (start) ((start + (k + 1 ) )) (str_l))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (split_words_rows_heap_125 output_ptrs_2 output_rows )
).

Definition split_words_entail_wit_9 := 
(
forall (str_l: (@list Z)) (txt: Z) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (len = (n - start ))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : ((Zlength (output_rows_2)) = out_size)) (PreH15 : ((Zlength (output_ptrs_2)) = out_size)) (PreH16 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (n)) )
  **  (CharArray.undef_seg w len (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (len = (n - start ))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : ((Zlength (output_rows_2)) = out_size)) (PreH16 : ((Zlength (output_ptrs_2)) = out_size)) (PreH17 : (w <> 0)) ,
  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (split_words_rows_heap_125 output_ptrs_2 output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (n)) )
).

Definition split_words_entail_wit_10 := 
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (0 <= start)) (PreH4 : (start < n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= n)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((Zlength (output_rows_2)) = out_size)) (PreH14 : ((Zlength (output_ptrs_2)) = out_size)) (PreH15 : (w <> 0)) ,
  (CharArray.full w (len + 1 ) (app ((word_payload_125 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (n)) )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (0 <= start)) (PreH4 : (start < n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= n)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((Zlength (output_rows_2)) = out_size)) (PreH14 : ((Zlength (output_ptrs_2)) = out_size)) (PreH15 : (w <> 0)) ,
  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((app ((word_payload_125 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) = (word_row_125 (str_l) (start) (n))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs_2)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (split_words_rows_heap_125 output_ptrs_2 output_rows )
).

Definition split_words_entail_wit_11_1 := 
forall (str_l: (@list Z)) (txt: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (start = (-1))) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size <= (n + 1 ))) (PreH16 : ((Zlength (output_rows_2)) = out_size)) (PreH17 : ((Zlength (output_ptrs_2)) = out_size)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
.

Definition split_words_entail_wit_11_2 := 
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < n)) (PreH3 : (0 <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (len = (n - start ))) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (output_rows_2)) = out_size)) (PreH12 : ((Zlength (output_ptrs_2)) = out_size)) (PreH13 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (n)) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = (out_size + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (out_size + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= start)) (PreH4 : (start < n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= n)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((Zlength (output_rows_2)) = out_size)) (PreH14 : ((Zlength (output_ptrs_2)) = out_size)) (PreH15 : (w <> 0)) ,
  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w (len + 1 ) (word_row_125 (str_l) (start) (n)) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = (out_size + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (out_size + 1 )) ”
  &&  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
).

Definition split_words_entail_wit_12 := 
(
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_4: Z) (retval_5: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_5 = 0)) (PreH2 : (retval_4 = 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (strchr_result str_l 44 retval_5 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_4 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (odd_lower_prefix_125 (str_l) (0))) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt_pre str_l )
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
) \/
(
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_4: Z) (retval_5: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_5 = 0)) (PreH2 : (retval_4 = 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (strchr_result str_l 44 retval_5 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_4 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
|--
  “ (0 = (odd_lower_prefix_125 (str_l) (0))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ”
  &&  (PtrArray.undef_full retval_3 (retval + 1 ) )
).

Definition split_words_entail_wit_12_split_goal_1 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_4: Z) (retval_5: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_5 = 0)) (PreH2 : (retval_4 = 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (strchr_result str_l 44 retval_5 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_4 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
|--
  “ (0 = (odd_lower_prefix_125 (str_l) (0))) ”
.

Definition split_words_entail_wit_12_split_goal_2 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_4: Z) (retval_5: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_5 = 0)) (PreH2 : (retval_4 = 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (strchr_result str_l 44 retval_5 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_4 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
|--
  “ (0 <= retval) ”
.

Definition split_words_entail_wit_12_split_goal_3 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_4: Z) (retval_5: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_5 = 0)) (PreH2 : (retval_4 = 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (strchr_result str_l 44 retval_5 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_4 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
|--
  “ (0 <= retval) ”
.

Definition split_words_entail_wit_12_split_goal_spatial := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_4: Z) (retval_5: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_5 = 0)) (PreH2 : (retval_4 = 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (strchr_result str_l 44 retval_5 txt_pre )) (PreH6 : (strchr_result str_l 32 retval_4 txt_pre )) (PreH7 : (retval = (string_length (str_l)))) (PreH8 : (0 <= ((string_length (str_l)) + 1 ))) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_split_words_input_125 str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (problem_125_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
|--
  (PtrArray.undef_full retval_3 (retval + 1 ) )
.

Definition split_words_entail_wit_13_1 := 
(
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) = 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
) \/
(
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) = 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH4 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  “ ((out_size + 1 ) = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
  &&  (PtrArray.undef_full data (n + 1 ) )
).

Definition split_words_entail_wit_13_1_split_goal_1 := 
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) = 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH4 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  “ ((out_size + 1 ) = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
.

Definition split_words_entail_wit_13_1_split_goal_spatial := 
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) = 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH4 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  (PtrArray.undef_full data (n + 1 ) )
.

Definition split_words_entail_wit_13_2 := 
(
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) > 122)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
) \/
(
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : ((Znth i (c_string (str_l)) 0) > 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
  &&  (PtrArray.undef_full data (n + 1 ) )
).

Definition split_words_entail_wit_13_2_split_goal_1 := 
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : ((Znth i (c_string (str_l)) 0) > 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
.

Definition split_words_entail_wit_13_2_split_goal_spatial := 
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : ((Znth i (c_string (str_l)) 0) > 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  (PtrArray.undef_full data (n + 1 ) )
.

Definition split_words_entail_wit_13_3 := 
(
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) < 97)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= i)) (PreH12 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
) \/
(
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : ((Znth i (c_string (str_l)) 0) < 97)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
  &&  (PtrArray.undef_full data (n + 1 ) )
).

Definition split_words_entail_wit_13_3_split_goal_1 := 
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : ((Znth i (c_string (str_l)) 0) < 97)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
.

Definition split_words_entail_wit_13_3_split_goal_spatial := 
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : ((Znth i (c_string (str_l)) 0) < 97)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  (PtrArray.undef_full data (n + 1 ) )
.

Definition split_words_entail_wit_13_4 := 
(
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) <> 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH3 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
) \/
(
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) <> 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH4 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
  &&  (PtrArray.undef_full data (n + 1 ) )
).

Definition split_words_entail_wit_13_4_split_goal_1 := 
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) <> 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH4 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (out_size = (odd_lower_prefix_125 (str_l) ((i + 1 )))) ”
.

Definition split_words_entail_wit_13_4_split_goal_spatial := 
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (((Znth i (c_string (str_l)) 0) % ( 2 ) ) <> 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= 122)) (PreH4 : ((Znth i (c_string (str_l)) 0) >= 97)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (PtrArray.undef_full data (n + 1 ) )
|--
  (PtrArray.undef_full data (n + 1 ) )
.

Definition split_words_entail_wit_14 := 
(
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (retval_2: Z) (out_l_2: (@list Z)) (PreH1 : (0 <= (retval + 1 ))) (PreH2 : ((Zlength (out_l_2)) = retval)) (PreH3 : (retval_2 <> 0)) (PreH4 : (1 <= retval)) (PreH5 : (retval < INT_MAX)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (i >= n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= n)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_missing_i data 0 0 (n + 1 ) )
  **  (CharArray.full retval_2 (retval + 1 ) (c_string (out_l_2)) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 1)
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (odd_lower_count_125 (str_l))) ” 
  &&  “ (1 <= retval) ” 
  &&  “ ((Zlength (out_l)) = retval) ” 
  &&  “ (retval_2 <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 1)
  **  (store_string txt str_l )
  **  ((data) # Ptr  |-> retval_2)
  **  (PtrArray.undef_seg data 1 (n + 1 ) )
  **  (CharArray.full retval_2 (retval + 1 ) (c_string (out_l)) )
) \/
(
forall (str_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (retval_2: Z) (out_l_2: (@list Z)) (PreH1 : (0 <= (retval + 1 ))) (PreH2 : ((Zlength (out_l_2)) = retval)) (PreH3 : (retval_2 <> 0)) (PreH4 : (1 <= retval)) (PreH5 : (retval < INT_MAX)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (i >= n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= n)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_missing_i data 0 0 (n + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((c_string (out_l_2)) = (c_string (out_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (odd_lower_count_125 (str_l))) ” 
  &&  “ (1 <= retval) ” 
  &&  “ ((Zlength (out_l)) = retval) ” 
  &&  “ (retval_2 <> 0) ”
  &&  ((data) # Ptr  |-> retval_2)
  **  (PtrArray.undef_seg data 1 (n + 1 ) )
).

Definition split_words_return_wit_1 := 
(
forall (txt_pre: Z) (str_l: (@list Z)) (out_l: (@list Z)) (out: Z) (data_2: Z) (n: Z) (out_size: Z) (len: Z) (w: Z) (txt: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size = (odd_lower_count_125 (str_l)))) (PreH8 : (1 <= len)) (PreH9 : ((Zlength (out_l)) = len)) (PreH10 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 1)
  **  (store_string txt str_l )
  **  ((data_2) # Ptr  |-> w)
  **  (PtrArray.undef_seg data_2 1 (n + 1 ) )
  **  (CharArray.full w (len + 1 ) (c_string (out_l)) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (problem_125_spec_z str_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string txt_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
) \/
(
forall (txt_pre: Z) (str_l: (@list Z)) (out_l: (@list Z)) (out: Z) (data_2: Z) (n: Z) (out_size: Z) (len: Z) (w: Z) (txt: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data_2 <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size = (odd_lower_count_125 (str_l)))) (PreH10 : (1 <= len)) (PreH11 : ((Zlength (out_l)) = len)) (PreH12 : (w <> 0)) ,
  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((data_2) # Ptr  |-> w)
  **  (PtrArray.undef_seg data_2 1 (n + 1 ) )
  **  (CharArray.full w (len + 1 ) (c_string (out_l)) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (1 = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (problem_125_spec_z str_l output_rows ) ”
  &&  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
).

Definition split_words_return_wit_2 := 
(
forall (txt_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data_2: Z) (n: Z) (start: Z) (out_size: Z) (txt: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : ((-1) <= start)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : ((Zlength (output_rows_2)) = out_size)) (PreH10 : ((Zlength (output_ptrs_2)) = out_size)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data_2 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (problem_125_spec_z str_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string txt_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
) \/
(
forall (txt_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data_2: Z) (n: Z) (start: Z) (out_size: Z) (txt: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : ((-1) <= start)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : ((Zlength (output_rows_2)) = out_size)) (PreH11 : ((Zlength (output_ptrs_2)) = out_size)) ,
  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (problem_125_spec_z str_l output_rows ) ”
  &&  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
).

Definition split_words_partial_solve_wit_1_pure := 
forall (txt_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_split_words_input_125 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_125_pre_z str_l )) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  (store_string txt_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ”
.

Definition split_words_partial_solve_wit_1_aux := 
forall (txt_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_split_words_input_125 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_125_pre_z str_l )) ,
  (store_string txt_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_split_words_input_125 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_125_pre_z str_l ) ”
  &&  (store_string txt_pre str_l )
.

Definition split_words_partial_solve_wit_1 := split_words_partial_solve_wit_1_pure -> split_words_partial_solve_wit_1_aux.

Definition split_words_partial_solve_wit_2_pure := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str_l)))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_split_words_input_125 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_125_pre_z str_l )) ,
  ((( &( "space_hit" ) )) # Ptr  |->_)
  **  (store_string txt_pre str_l )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (valid_string str_l ) ” 
  &&  “ (0 <= 32) ” 
  &&  “ (32 <= 127) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ”
.

Definition split_words_partial_solve_wit_2_aux := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str_l)))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_split_words_input_125 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_125_pre_z str_l )) ,
  (store_string txt_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ (0 <= 32) ” 
  &&  “ (32 <= 127) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_split_words_input_125 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_125_pre_z str_l ) ”
  &&  (store_string txt_pre str_l )
.

Definition split_words_partial_solve_wit_2 := split_words_partial_solve_wit_2_pure -> split_words_partial_solve_wit_2_aux.

Definition split_words_partial_solve_wit_3_pure := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_split_words_input_125 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_125_pre_z str_l )) ,
  ((( &( "comma_hit" ) )) # Ptr  |->_)
  **  (store_string txt_pre str_l )
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (valid_string str_l ) ” 
  &&  “ (0 <= 44) ” 
  &&  “ (44 <= 127) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ”
.

Definition split_words_partial_solve_wit_3_aux := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_split_words_input_125 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_125_pre_z str_l )) ,
  (store_string txt_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ (0 <= 44) ” 
  &&  “ (44 <= 127) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ” 
  &&  “ (strchr_result str_l 32 retval_2 txt_pre ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_split_words_input_125 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_125_pre_z str_l ) ”
  &&  (store_string txt_pre str_l )
.

Definition split_words_partial_solve_wit_3 := split_words_partial_solve_wit_3_pure -> split_words_partial_solve_wit_3_aux.

Definition split_words_partial_solve_wit_4 := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH2 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_split_words_input_125 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_125_pre_z str_l )) ,
  (store_string txt_pre str_l )
|--
  “ (strchr_result str_l 44 retval_3 txt_pre ) ” 
  &&  “ (strchr_result str_l 32 retval_2 txt_pre ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_split_words_input_125 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_125_pre_z str_l ) ”
  &&  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
.

Definition split_words_partial_solve_wit_5_pure := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH3 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH4 : (retval = (string_length (str_l)))) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_split_words_input_125 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_125_pre_z str_l )) ,
  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "comma_hit" ) )) # Ptr  |-> retval_3)
  **  ((( &( "space_hit" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "data" ) )) # Ptr  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_4)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= (retval + 1 )) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition split_words_partial_solve_wit_5_aux := 
forall (txt_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (strchr_result str_l 44 retval_3 txt_pre )) (PreH3 : (strchr_result str_l 32 retval_2 txt_pre )) (PreH4 : (retval = (string_length (str_l)))) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_split_words_input_125 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_125_pre_z str_l )) ,
  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  “ (0 <= (retval + 1 )) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (retval_4 <> 0) ” 
  &&  “ (strchr_result str_l 44 retval_3 txt_pre ) ” 
  &&  “ (strchr_result str_l 32 retval_2 txt_pre ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_split_words_input_125 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_125_pre_z str_l ) ”
  &&  ((&((retval_4)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_4)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full txt_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
.

Definition split_words_partial_solve_wit_5 := split_words_partial_solve_wit_5_pure -> split_words_partial_solve_wit_5_aux.

Definition split_words_partial_solve_wit_6 := 
forall (str_l: (@list Z)) (txt: Z) (sep_v: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = sep_v)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start <= i)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (out_size <= (n + 1 ))) (PreH18 : ((Zlength (output_rows)) = out_size)) (PreH19 : ((Zlength (output_ptrs)) = out_size)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = sep_v) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
.

Definition split_words_partial_solve_wit_7 := 
forall (str_l: (@list Z)) (txt: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (len = (i - start ))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= n)) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) (PreH19 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition split_words_partial_solve_wit_8 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (start: Z) (i: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < i)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size <= n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((Zlength (output_rows)) = out_size)) (PreH15 : ((Zlength (output_ptrs)) = out_size)) (PreH16 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (i)) )
  **  (CharArray.undef_seg w len (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len len (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (i)) )
.

Definition split_words_partial_solve_wit_9 := 
forall (str_l: (@list Z)) (txt: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (start: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start <= i)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size <= (n + 1 ))) (PreH17 : ((Zlength (output_rows)) = out_size)) (PreH18 : ((Zlength (output_ptrs)) = out_size)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ”
  &&  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
.

Definition split_words_partial_solve_wit_10 := 
forall (str_l: (@list Z)) (txt: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (0 <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (len = (n - start ))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : ((Zlength (output_rows)) = out_size)) (PreH15 : ((Zlength (output_ptrs)) = out_size)) (PreH16 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition split_words_partial_solve_wit_11 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (start: Z) (n: Z) (len: Z) (out_size: Z) (out: Z) (data: Z) (w: Z) (txt: Z) (PreH1 : (0 <= start)) (PreH2 : (start < n)) (PreH3 : (0 <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (len = (n - start ))) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (output_rows)) = out_size)) (PreH12 : ((Zlength (output_ptrs)) = out_size)) (PreH13 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string txt str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (n)) )
  **  (CharArray.undef_seg w len (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = out_size) ” 
  &&  “ ((Zlength (output_ptrs)) = out_size) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len len (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (split_words_rows_heap_125 output_ptrs output_rows )
  **  (CharArray.full w len (word_payload_125 (str_l) (start) (n)) )
.

Definition split_words_partial_solve_wit_12_pure := 
forall (str_l: (@list Z)) (txt: Z) (w_v: Z) (len_v: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= out_size) ” 
  &&  “ (out_size < INT_MAX) ”
.

Definition split_words_partial_solve_wit_12_aux := 
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string txt str_l )
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= out_size) ” 
  &&  “ (out_size < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size = (odd_lower_prefix_125 (str_l) (i))) ”
  &&  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full data (n + 1 ) )
.

Definition split_words_partial_solve_wit_12 := split_words_partial_solve_wit_12_pure -> split_words_partial_solve_wit_12_aux.

Definition split_words_partial_solve_wit_13 := 
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (1 <= retval)) (PreH2 : (retval < INT_MAX)) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (1 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size = (odd_lower_prefix_125 (str_l) (i))) ”
  &&  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full data (n + 1 ) )
.

Definition split_words_partial_solve_wit_14_pure := 
forall (str_l: (@list Z)) (txt: Z) (comma_hit_v: Z) (space_hit_v: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (1 <= retval)) (PreH3 : (retval < INT_MAX)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (i >= n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "space_hit" ) )) # Ptr  |-> space_hit_v)
  **  ((( &( "comma_hit" ) )) # Ptr  |-> comma_hit_v)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> retval_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "txt" ) )) # Ptr  |-> txt)
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= out_size) ” 
  &&  “ (out_size < INT_MAX) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < INT_MAX) ”
.

Definition split_words_partial_solve_wit_14_aux := 
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (1 <= retval)) (PreH3 : (retval < INT_MAX)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (i >= n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= out_size) ” 
  &&  “ (out_size < INT_MAX) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size = (odd_lower_prefix_125 (str_l) (i))) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full data (n + 1 ) )
.

Definition split_words_partial_solve_wit_14 := split_words_partial_solve_wit_14_pure -> split_words_partial_solve_wit_14_aux.

Definition split_words_partial_solve_wit_15 := 
forall (str_l: (@list Z)) (txt: Z) (out_size: Z) (data: Z) (out: Z) (n: Z) (i: Z) (retval: Z) (retval_2: Z) (out_l: (@list Z)) (PreH1 : ((Zlength (out_l)) = retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (1 <= retval)) (PreH4 : (retval < INT_MAX)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (i >= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (out_size = (odd_lower_prefix_125 (str_l) (i)))) ,
  (CharArray.full retval_2 (retval + 1 ) (c_string (out_l)) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full data (n + 1 ) )
|--
  “ (0 <= (retval + 1 )) ” 
  &&  “ ((Zlength (out_l)) = retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size = (odd_lower_prefix_125 (str_l) (i))) ”
  &&  (((data + (0 * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i data 0 0 (n + 1 ) )
  **  (CharArray.full retval_2 (retval + 1 ) (c_string (out_l)) )
  **  (CharArray.full txt ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_decimal_len_safety_wit_1 : decimal_len_safety_wit_1.
Axiom proof_of_decimal_len_safety_wit_2 : decimal_len_safety_wit_2.
Axiom proof_of_decimal_len_safety_wit_3 : decimal_len_safety_wit_3.
Axiom proof_of_decimal_len_safety_wit_4 : decimal_len_safety_wit_4.
Axiom proof_of_decimal_len_safety_wit_5 : decimal_len_safety_wit_5.
Axiom proof_of_decimal_len_safety_wit_6 : decimal_len_safety_wit_6.
Axiom proof_of_decimal_len_safety_wit_7 : decimal_len_safety_wit_7.
Axiom proof_of_decimal_len_safety_wit_8 : decimal_len_safety_wit_8.
Axiom proof_of_decimal_len_safety_wit_9 : decimal_len_safety_wit_9.
Axiom proof_of_decimal_len_safety_wit_10 : decimal_len_safety_wit_10.
Axiom proof_of_decimal_len_safety_wit_11 : decimal_len_safety_wit_11.
Axiom proof_of_decimal_len_safety_wit_12 : decimal_len_safety_wit_12.
Axiom proof_of_decimal_len_safety_wit_13 : decimal_len_safety_wit_13.
Axiom proof_of_decimal_len_safety_wit_14 : decimal_len_safety_wit_14.
Axiom proof_of_decimal_len_safety_wit_15 : decimal_len_safety_wit_15.
Axiom proof_of_decimal_len_safety_wit_16 : decimal_len_safety_wit_16.
Axiom proof_of_decimal_len_safety_wit_17 : decimal_len_safety_wit_17.
Axiom proof_of_decimal_len_safety_wit_18 : decimal_len_safety_wit_18.
Axiom proof_of_decimal_len_safety_wit_19 : decimal_len_safety_wit_19.
Axiom proof_of_decimal_len_return_wit_1 : decimal_len_return_wit_1.
Axiom proof_of_decimal_len_return_wit_2 : decimal_len_return_wit_2.
Axiom proof_of_decimal_len_return_wit_3 : decimal_len_return_wit_3.
Axiom proof_of_decimal_len_return_wit_4 : decimal_len_return_wit_4.
Axiom proof_of_decimal_len_return_wit_5 : decimal_len_return_wit_5.
Axiom proof_of_decimal_len_return_wit_6 : decimal_len_return_wit_6.
Axiom proof_of_decimal_len_return_wit_7 : decimal_len_return_wit_7.
Axiom proof_of_decimal_len_return_wit_8 : decimal_len_return_wit_8.
Axiom proof_of_decimal_len_return_wit_9 : decimal_len_return_wit_9.
Axiom proof_of_decimal_len_return_wit_10 : decimal_len_return_wit_10.
Axiom proof_of_write_decimal_safety_wit_1 : write_decimal_safety_wit_1.
Axiom proof_of_write_decimal_safety_wit_2 : write_decimal_safety_wit_2.
Axiom proof_of_write_decimal_safety_wit_3 : write_decimal_safety_wit_3.
Axiom proof_of_write_decimal_safety_wit_4 : write_decimal_safety_wit_4.
Axiom proof_of_write_decimal_safety_wit_5 : write_decimal_safety_wit_5.
Axiom proof_of_write_decimal_safety_wit_6 : write_decimal_safety_wit_6.
Axiom proof_of_write_decimal_safety_wit_7 : write_decimal_safety_wit_7.
Axiom proof_of_write_decimal_safety_wit_8 : write_decimal_safety_wit_8.
Axiom proof_of_write_decimal_safety_wit_9 : write_decimal_safety_wit_9.
Axiom proof_of_write_decimal_safety_wit_10 : write_decimal_safety_wit_10.
Axiom proof_of_write_decimal_safety_wit_11 : write_decimal_safety_wit_11.
Axiom proof_of_write_decimal_entail_wit_1 : write_decimal_entail_wit_1.
Axiom proof_of_write_decimal_entail_wit_2 : write_decimal_entail_wit_2.
Axiom proof_of_write_decimal_return_wit_1 : write_decimal_return_wit_1.
Axiom proof_of_write_decimal_partial_solve_wit_1 : write_decimal_partial_solve_wit_1.
Axiom proof_of_write_decimal_partial_solve_wit_2 : write_decimal_partial_solve_wit_2.
Axiom proof_of_split_words_safety_wit_1 : split_words_safety_wit_1.
Axiom proof_of_split_words_safety_wit_2 : split_words_safety_wit_2.
Axiom proof_of_split_words_safety_wit_3 : split_words_safety_wit_3.
Axiom proof_of_split_words_safety_wit_4 : split_words_safety_wit_4.
Axiom proof_of_split_words_safety_wit_5 : split_words_safety_wit_5.
Axiom proof_of_split_words_safety_wit_6 : split_words_safety_wit_6.
Axiom proof_of_split_words_safety_wit_7 : split_words_safety_wit_7.
Axiom proof_of_split_words_safety_wit_8 : split_words_safety_wit_8.
Axiom proof_of_split_words_safety_wit_9 : split_words_safety_wit_9.
Axiom proof_of_split_words_safety_wit_10 : split_words_safety_wit_10.
Axiom proof_of_split_words_safety_wit_11 : split_words_safety_wit_11.
Axiom proof_of_split_words_safety_wit_12 : split_words_safety_wit_12.
Axiom proof_of_split_words_safety_wit_13 : split_words_safety_wit_13.
Axiom proof_of_split_words_safety_wit_14 : split_words_safety_wit_14.
Axiom proof_of_split_words_safety_wit_15 : split_words_safety_wit_15.
Axiom proof_of_split_words_safety_wit_16 : split_words_safety_wit_16.
Axiom proof_of_split_words_safety_wit_17 : split_words_safety_wit_17.
Axiom proof_of_split_words_safety_wit_18 : split_words_safety_wit_18.
Axiom proof_of_split_words_safety_wit_19 : split_words_safety_wit_19.
Axiom proof_of_split_words_safety_wit_20 : split_words_safety_wit_20.
Axiom proof_of_split_words_safety_wit_21 : split_words_safety_wit_21.
Axiom proof_of_split_words_safety_wit_22 : split_words_safety_wit_22.
Axiom proof_of_split_words_safety_wit_23 : split_words_safety_wit_23.
Axiom proof_of_split_words_safety_wit_24 : split_words_safety_wit_24.
Axiom proof_of_split_words_safety_wit_25 : split_words_safety_wit_25.
Axiom proof_of_split_words_safety_wit_26 : split_words_safety_wit_26.
Axiom proof_of_split_words_safety_wit_27 : split_words_safety_wit_27.
Axiom proof_of_split_words_safety_wit_28 : split_words_safety_wit_28.
Axiom proof_of_split_words_safety_wit_29 : split_words_safety_wit_29.
Axiom proof_of_split_words_safety_wit_30 : split_words_safety_wit_30.
Axiom proof_of_split_words_safety_wit_31 : split_words_safety_wit_31.
Axiom proof_of_split_words_safety_wit_32 : split_words_safety_wit_32.
Axiom proof_of_split_words_safety_wit_33 : split_words_safety_wit_33.
Axiom proof_of_split_words_safety_wit_34 : split_words_safety_wit_34.
Axiom proof_of_split_words_safety_wit_35 : split_words_safety_wit_35.
Axiom proof_of_split_words_safety_wit_36 : split_words_safety_wit_36.
Axiom proof_of_split_words_safety_wit_37 : split_words_safety_wit_37.
Axiom proof_of_split_words_safety_wit_38 : split_words_safety_wit_38.
Axiom proof_of_split_words_safety_wit_39 : split_words_safety_wit_39.
Axiom proof_of_split_words_safety_wit_40 : split_words_safety_wit_40.
Axiom proof_of_split_words_safety_wit_41 : split_words_safety_wit_41.
Axiom proof_of_split_words_safety_wit_42 : split_words_safety_wit_42.
Axiom proof_of_split_words_safety_wit_43 : split_words_safety_wit_43.
Axiom proof_of_split_words_safety_wit_44 : split_words_safety_wit_44.
Axiom proof_of_split_words_safety_wit_45 : split_words_safety_wit_45.
Axiom proof_of_split_words_safety_wit_46 : split_words_safety_wit_46.
Axiom proof_of_split_words_safety_wit_47 : split_words_safety_wit_47.
Axiom proof_of_split_words_safety_wit_48 : split_words_safety_wit_48.
Axiom proof_of_split_words_safety_wit_49 : split_words_safety_wit_49.
Axiom proof_of_split_words_safety_wit_50 : split_words_safety_wit_50.
Axiom proof_of_split_words_safety_wit_51 : split_words_safety_wit_51.
Axiom proof_of_split_words_safety_wit_52 : split_words_safety_wit_52.
Axiom proof_of_split_words_safety_wit_53 : split_words_safety_wit_53.
Axiom proof_of_split_words_safety_wit_54 : split_words_safety_wit_54.
Axiom proof_of_split_words_safety_wit_55 : split_words_safety_wit_55.
Axiom proof_of_split_words_safety_wit_56 : split_words_safety_wit_56.
Axiom proof_of_split_words_safety_wit_57 : split_words_safety_wit_57.
Axiom proof_of_split_words_safety_wit_58 : split_words_safety_wit_58.
Axiom proof_of_split_words_safety_wit_59 : split_words_safety_wit_59.
Axiom proof_of_split_words_safety_wit_60 : split_words_safety_wit_60.
Axiom proof_of_split_words_safety_wit_61 : split_words_safety_wit_61.
Axiom proof_of_split_words_safety_wit_62 : split_words_safety_wit_62.
Axiom proof_of_split_words_safety_wit_63 : split_words_safety_wit_63.
Axiom proof_of_split_words_safety_wit_64 : split_words_safety_wit_64.
Axiom proof_of_split_words_safety_wit_65 : split_words_safety_wit_65.
Axiom proof_of_split_words_safety_wit_66 : split_words_safety_wit_66.
Axiom proof_of_split_words_safety_wit_67 : split_words_safety_wit_67.
Axiom proof_of_split_words_safety_wit_68 : split_words_safety_wit_68.
Axiom proof_of_split_words_safety_wit_69 : split_words_safety_wit_69.
Axiom proof_of_split_words_safety_wit_70 : split_words_safety_wit_70.
Axiom proof_of_split_words_safety_wit_71 : split_words_safety_wit_71.
Axiom proof_of_split_words_safety_wit_72 : split_words_safety_wit_72.
Axiom proof_of_split_words_safety_wit_73 : split_words_safety_wit_73.
Axiom proof_of_split_words_safety_wit_74 : split_words_safety_wit_74.
Axiom proof_of_split_words_safety_wit_75 : split_words_safety_wit_75.
Axiom proof_of_split_words_safety_wit_76 : split_words_safety_wit_76.
Axiom proof_of_split_words_safety_wit_77 : split_words_safety_wit_77.
Axiom proof_of_split_words_safety_wit_78 : split_words_safety_wit_78.
Axiom proof_of_split_words_safety_wit_79 : split_words_safety_wit_79.
Axiom proof_of_split_words_safety_wit_80 : split_words_safety_wit_80.
Axiom proof_of_split_words_safety_wit_81 : split_words_safety_wit_81.
Axiom proof_of_split_words_safety_wit_82 : split_words_safety_wit_82.
Axiom proof_of_split_words_safety_wit_83 : split_words_safety_wit_83.
Axiom proof_of_split_words_safety_wit_84 : split_words_safety_wit_84.
Axiom proof_of_split_words_entail_wit_1_1 : split_words_entail_wit_1_1.
Axiom proof_of_split_words_entail_wit_1_2 : split_words_entail_wit_1_2.
Axiom proof_of_split_words_entail_wit_2 : split_words_entail_wit_2.
Axiom proof_of_split_words_entail_wit_3 : split_words_entail_wit_3.
Axiom proof_of_split_words_entail_wit_4 : split_words_entail_wit_4.
Axiom proof_of_split_words_entail_wit_5 : split_words_entail_wit_5.
Axiom proof_of_split_words_entail_wit_6_1 : split_words_entail_wit_6_1.
Axiom proof_of_split_words_entail_wit_6_2 : split_words_entail_wit_6_2.
Axiom proof_of_split_words_entail_wit_6_3 : split_words_entail_wit_6_3.
Axiom proof_of_split_words_entail_wit_6_4 : split_words_entail_wit_6_4.
Axiom proof_of_split_words_entail_wit_7 : split_words_entail_wit_7.
Axiom proof_of_split_words_entail_wit_8 : split_words_entail_wit_8.
Axiom proof_of_split_words_entail_wit_9 : split_words_entail_wit_9.
Axiom proof_of_split_words_entail_wit_10 : split_words_entail_wit_10.
Axiom proof_of_split_words_entail_wit_11_1 : split_words_entail_wit_11_1.
Axiom proof_of_split_words_entail_wit_11_2 : split_words_entail_wit_11_2.
Axiom proof_of_split_words_entail_wit_12 : split_words_entail_wit_12.
Axiom proof_of_split_words_entail_wit_13_1 : split_words_entail_wit_13_1.
Axiom proof_of_split_words_entail_wit_13_2 : split_words_entail_wit_13_2.
Axiom proof_of_split_words_entail_wit_13_3 : split_words_entail_wit_13_3.
Axiom proof_of_split_words_entail_wit_13_4 : split_words_entail_wit_13_4.
Axiom proof_of_split_words_entail_wit_14 : split_words_entail_wit_14.
Axiom proof_of_split_words_return_wit_1 : split_words_return_wit_1.
Axiom proof_of_split_words_return_wit_2 : split_words_return_wit_2.
Axiom proof_of_split_words_partial_solve_wit_1_pure : split_words_partial_solve_wit_1_pure.
Axiom proof_of_split_words_partial_solve_wit_1 : split_words_partial_solve_wit_1.
Axiom proof_of_split_words_partial_solve_wit_2_pure : split_words_partial_solve_wit_2_pure.
Axiom proof_of_split_words_partial_solve_wit_2 : split_words_partial_solve_wit_2.
Axiom proof_of_split_words_partial_solve_wit_3_pure : split_words_partial_solve_wit_3_pure.
Axiom proof_of_split_words_partial_solve_wit_3 : split_words_partial_solve_wit_3.
Axiom proof_of_split_words_partial_solve_wit_4 : split_words_partial_solve_wit_4.
Axiom proof_of_split_words_partial_solve_wit_5_pure : split_words_partial_solve_wit_5_pure.
Axiom proof_of_split_words_partial_solve_wit_5 : split_words_partial_solve_wit_5.
Axiom proof_of_split_words_partial_solve_wit_6 : split_words_partial_solve_wit_6.
Axiom proof_of_split_words_partial_solve_wit_7 : split_words_partial_solve_wit_7.
Axiom proof_of_split_words_partial_solve_wit_8 : split_words_partial_solve_wit_8.
Axiom proof_of_split_words_partial_solve_wit_9 : split_words_partial_solve_wit_9.
Axiom proof_of_split_words_partial_solve_wit_10 : split_words_partial_solve_wit_10.
Axiom proof_of_split_words_partial_solve_wit_11 : split_words_partial_solve_wit_11.
Axiom proof_of_split_words_partial_solve_wit_12_pure : split_words_partial_solve_wit_12_pure.
Axiom proof_of_split_words_partial_solve_wit_12 : split_words_partial_solve_wit_12.
Axiom proof_of_split_words_partial_solve_wit_13 : split_words_partial_solve_wit_13.
Axiom proof_of_split_words_partial_solve_wit_14_pure : split_words_partial_solve_wit_14_pure.
Axiom proof_of_split_words_partial_solve_wit_14 : split_words_partial_solve_wit_14.
Axiom proof_of_split_words_partial_solve_wit_15 : split_words_partial_solve_wit_15.

End VC_Correct.
