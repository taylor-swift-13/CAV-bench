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
Require Import p156_int_to_mini_romank.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function append_roman_digit -----*)

Definition append_roman_digit_safety_wit_1 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_roman_digit_safety_wit_2 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_3 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_4 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_5 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_6 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_7 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_8 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_9 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_10 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition append_roman_digit_safety_wit_11 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_12 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_13 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_14 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_15 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 3 )) ”
.

Definition append_roman_digit_safety_wit_16 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition append_roman_digit_safety_wit_17 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition append_roman_digit_safety_wit_18 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_19 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_20 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_21 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_22 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition append_roman_digit_safety_wit_23 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_24 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_25 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition append_roman_digit_safety_wit_26 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_27 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_28 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_29 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_30 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition append_roman_digit_safety_wit_31 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_32 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_33 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_34 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_35 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 3 )) ”
.

Definition append_roman_digit_safety_wit_36 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition append_roman_digit_safety_wit_37 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition append_roman_digit_safety_wit_38 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_39 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_40 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_41 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_42 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 3 )) ”
.

Definition append_roman_digit_safety_wit_43 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition append_roman_digit_safety_wit_44 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 3 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 3 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 4 )) ”
.

Definition append_roman_digit_safety_wit_45 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 3 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 3 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition append_roman_digit_safety_wit_46 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_47 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_48 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> ten_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_49 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> ten_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_return_wit_1 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> ten_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < 64) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 2 ) 64 )
.

Definition append_roman_digit_return_wit_2 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 3 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 3 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 4 )) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ ((pos_pre + 4 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 4 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 4 ) 64 )
.

Definition append_roman_digit_return_wit_3 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 3 )) ” 
  &&  “ ((pos_pre + 3 ) < 64) ” 
  &&  “ ((pos_pre + 3 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 3 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 3 ) 64 )
.

Definition append_roman_digit_return_wit_4 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < 64) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 2 ) 64 )
.

Definition append_roman_digit_return_wit_5 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 1 )) ” 
  &&  “ ((pos_pre + 1 ) < 64) ” 
  &&  “ ((pos_pre + 1 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 1 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
.

Definition append_roman_digit_return_wit_6 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> five_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < 64) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 2 ) 64 )
.

Definition append_roman_digit_return_wit_7 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 3 )) ” 
  &&  “ ((pos_pre + 3 ) < 64) ” 
  &&  “ ((pos_pre + 3 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 3 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 3 ) 64 )
.

Definition append_roman_digit_return_wit_8 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < 64) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 2 ) 64 )
.

Definition append_roman_digit_return_wit_9 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 1 )) ” 
  &&  “ ((pos_pre + 1 ) < 64) ” 
  &&  “ ((pos_pre + 1 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 1 ) chunk )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
.

Definition append_roman_digit_return_wit_10 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= pos_pre) ” 
  &&  “ (pos_pre < 64) ” 
  &&  “ (pos_pre = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre pos_pre chunk )
  **  (CharArray.undef_seg out_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_1 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre = 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_2 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_3 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
.

Definition append_roman_digit_partial_solve_wit_4 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_5 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
.

Definition append_roman_digit_partial_solve_wit_6 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 2 ) ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
.

Definition append_roman_digit_partial_solve_wit_7 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_8 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
.

Definition append_roman_digit_partial_solve_wit_9 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre = 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_10 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_11 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
.

Definition append_roman_digit_partial_solve_wit_12 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_13 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
.

Definition append_roman_digit_partial_solve_wit_14 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 2 ) ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
.

Definition append_roman_digit_partial_solve_wit_15 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_16 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
.

Definition append_roman_digit_partial_solve_wit_17 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 2 ) ((pos_pre + 1 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
.

Definition append_roman_digit_partial_solve_wit_18 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
|--
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 3 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 3 ) ((pos_pre + 2 ) + 1 ) 64 )
  **  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |-> one_pre)
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> five_pre)
.

Definition append_roman_digit_partial_solve_wit_19 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre pos_pre 64 )
|--
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre 64 )
.

Definition append_roman_digit_partial_solve_wit_20 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) ,
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (CharArray.undef_seg out_pre (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
|--
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) 64 )
  **  (((out_pre + (pos_pre * sizeof(CHAR) ) )) # Char  |-> one_pre)
.

(*----- Function p156_int_to_mini_romank -----*)

Definition p156_int_to_mini_romank_safety_wit_1 := 
forall (number_pre: Z) ,
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_2 := 
forall (number_pre: Z) ,
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  ((( &( "h" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_3 := 
forall (number_pre: Z) ,
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_4 := 
forall (number_pre: Z) ,
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  ((( &( "o" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_5 := 
forall (number_pre: Z) ,
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (64 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 64) ”
.

Definition p156_int_to_mini_romank_safety_wit_6 := 
forall (number_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (1000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition p156_int_to_mini_romank_safety_wit_7 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_8 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (109 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 109) ”
.

Definition p156_int_to_mini_romank_safety_wit_9 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p156_int_to_mini_romank_safety_wit_10 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (((number_pre ÷ 100 ) <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_11 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ ((number_pre <> (INT_MIN)) \/ (100 <> (-1))) ” 
  &&  “ (100 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_12 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p156_int_to_mini_romank_safety_wit_13 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_14 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (((number_pre ÷ 100 ) <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_15 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ ((number_pre <> (INT_MIN)) \/ (100 <> (-1))) ” 
  &&  “ (100 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_16 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p156_int_to_mini_romank_safety_wit_17 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_18 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p156_int_to_mini_romank_safety_wit_19 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (109 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 109) ”
.

Definition p156_int_to_mini_romank_safety_wit_20 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p156_int_to_mini_romank_safety_wit_21 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p156_int_to_mini_romank_safety_wit_22 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (109 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 109) ”
.

Definition p156_int_to_mini_romank_safety_wit_23 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p156_int_to_mini_romank_safety_wit_24 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (((number_pre ÷ 10 ) <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_25 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ ((number_pre <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_26 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_27 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_28 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (((number_pre ÷ 10 ) <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_29 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ ((number_pre <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_30 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_31 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_32 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p156_int_to_mini_romank_safety_wit_33 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p156_int_to_mini_romank_safety_wit_34 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (108 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 108) ”
.

Definition p156_int_to_mini_romank_safety_wit_35 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p156_int_to_mini_romank_safety_wit_36 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p156_int_to_mini_romank_safety_wit_37 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_2 chunk )
  **  (CharArray.undef_seg retval retval_2 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_2)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (108 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 108) ”
.

Definition p156_int_to_mini_romank_safety_wit_38 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ ((number_pre <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_39 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_40 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ ((number_pre <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_41 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_42 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p156_int_to_mini_romank_safety_wit_43 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p156_int_to_mini_romank_safety_wit_44 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (118 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 118) ”
.

Definition p156_int_to_mini_romank_safety_wit_45 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p156_int_to_mini_romank_safety_wit_46 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p156_int_to_mini_romank_safety_wit_47 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.undef_seg retval retval_3 64 )
  **  (CharArray.full retval retval_2 chunk )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_3)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (118 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 118) ”
.

Definition p156_int_to_mini_romank_safety_wit_48 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) (chunk_3: (@list Z)) (retval_4: Z) ,
  “ (roman_digit 105 120 118 (number_pre % ( 10 ) ) chunk_3 ) ” 
  &&  “ (retval_3 <= retval_4) ” 
  &&  “ (retval_4 < 64) ” 
  &&  “ (retval_4 = (retval_3 + (Zlength (chunk_3)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_4 chunk_3 )
  **  (CharArray.undef_seg retval retval_4 64 )
  **  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.full retval retval_2 chunk )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_4)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_49 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) (chunk_3: (@list Z)) (retval_4: Z) ,
  “ (roman_digit 105 120 118 (number_pre % ( 10 ) ) chunk_3 ) ” 
  &&  “ (retval_3 <= retval_4) ” 
  &&  “ (retval_4 < 64) ” 
  &&  “ (retval_4 = (retval_3 + (Zlength (chunk_3)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_4 chunk_3 )
  **  (CharArray.undef_seg retval retval_4 64 )
  **  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval_4)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_return_wit_1 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) (chunk_3: (@list Z)) (retval_4: Z) ,
  “ (0 <= retval_4) ” 
  &&  “ (roman_digit 105 120 118 (number_pre % ( 10 ) ) chunk_3 ) ” 
  &&  “ (retval_3 <= retval_4) ” 
  &&  “ (retval_4 < 64) ” 
  &&  “ (retval_4 = (retval_3 + (Zlength (chunk_3)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval (retval_4 + 1 ) (app (chunk_3) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg retval (retval_4 + 1 ) 64 )
  **  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.full retval retval_2 chunk )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < 64) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_156_spec number_pre out_l ) ”
  &&  (CharArray.full retval (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg retval (len + 1 ) 64 )
.

Definition p156_int_to_mini_romank_return_wit_2 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) (chunk_3: (@list Z)) (retval_4: Z) ,
  “ (0 <= retval_4) ” 
  &&  “ (roman_digit 105 120 118 (number_pre % ( 10 ) ) chunk_3 ) ” 
  &&  “ (retval_3 <= retval_4) ” 
  &&  “ (retval_4 < 64) ” 
  &&  “ (retval_4 = (retval_3 + (Zlength (chunk_3)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval (retval_4 + 1 ) (app (chunk_3) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg retval (retval_4 + 1 ) 64 )
  **  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < 64) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_156_spec number_pre out_l ) ”
  &&  (CharArray.full retval (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg retval (len + 1 ) 64 )
.

Definition p156_int_to_mini_romank_partial_solve_wit_1_pure := 
forall (number_pre: Z) ,
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (64 > 0) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_1_aux := 
forall (number_pre: Z) ,
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  emp
|--
  “ (64 > 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  emp
.

Definition p156_int_to_mini_romank_partial_solve_wit_1 := p156_int_to_mini_romank_partial_solve_wit_1_pure -> p156_int_to_mini_romank_partial_solve_wit_1_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_2 := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
|--
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 64 )
.

Definition p156_int_to_mini_romank_partial_solve_wit_3_pure := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= 1) ” 
  &&  “ ((1 + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 109) ” 
  &&  “ (109 <= 127) ” 
  &&  “ (0 <= 100) ” 
  &&  “ (100 <= 127) ” 
  &&  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_3_aux := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
|--
  “ (0 <= 1) ” 
  &&  “ ((1 + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 109) ” 
  &&  “ (109 <= 127) ” 
  &&  “ (0 <= 100) ” 
  &&  “ (100 <= 127) ” 
  &&  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval 1 64 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
.

Definition p156_int_to_mini_romank_partial_solve_wit_3 := p156_int_to_mini_romank_partial_solve_wit_3_pure -> p156_int_to_mini_romank_partial_solve_wit_3_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_4_pure := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= 0) ” 
  &&  “ ((0 + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 109) ” 
  &&  “ (109 <= 127) ” 
  &&  “ (0 <= 100) ” 
  &&  “ (100 <= 127) ” 
  &&  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_4_aux := 
forall (number_pre: Z) (retval: Z) ,
  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_full retval 64 )
|--
  “ (0 <= 0) ” 
  &&  “ ((0 + 4 ) < 64) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 109) ” 
  &&  “ (109 <= 127) ” 
  &&  “ (0 <= 100) ” 
  &&  “ (100 <= 127) ” 
  &&  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval 0 64 )
.

Definition p156_int_to_mini_romank_partial_solve_wit_4 := p156_int_to_mini_romank_partial_solve_wit_4_pure -> p156_int_to_mini_romank_partial_solve_wit_4_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_5_pure := 
forall (number_pre: Z) (retval_2: Z) (chunk: (@list Z)) (retval: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval_2 retval chunk )
  **  (CharArray.undef_seg retval_2 retval 64 )
  **  (((retval_2 + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= retval) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 108) ” 
  &&  “ (108 <= 127) ” 
  &&  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ” 
  &&  “ ((retval + 4 ) < 64) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_5_aux := 
forall (number_pre: Z) (retval_2: Z) (chunk: (@list Z)) (retval: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval_2 retval chunk )
  **  (CharArray.undef_seg retval_2 retval 64 )
  **  (((retval_2 + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
|--
  “ (0 <= retval) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 108) ” 
  &&  “ (108 <= 127) ” 
  &&  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ” 
  &&  “ ((retval + 4 ) < 64) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval_2 retval 64 )
  **  (CharArray.full retval_2 retval chunk )
  **  (((retval_2 + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
.

Definition p156_int_to_mini_romank_partial_solve_wit_5 := p156_int_to_mini_romank_partial_solve_wit_5_pure -> p156_int_to_mini_romank_partial_solve_wit_5_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_6_pure := 
forall (number_pre: Z) (retval_2: Z) (chunk: (@list Z)) (retval: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval_2 retval chunk )
  **  (CharArray.undef_seg retval_2 retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= retval) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 108) ” 
  &&  “ (108 <= 127) ” 
  &&  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ” 
  &&  “ ((retval + 4 ) < 64) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_6_aux := 
forall (number_pre: Z) (retval_2: Z) (chunk: (@list Z)) (retval: Z) ,
  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval_2 retval chunk )
  **  (CharArray.undef_seg retval_2 retval 64 )
|--
  “ (0 <= retval) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 108) ” 
  &&  “ (108 <= 127) ” 
  &&  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ” 
  &&  “ ((retval + 4 ) < 64) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval_2 retval 64 )
  **  (CharArray.full retval_2 retval chunk )
.

Definition p156_int_to_mini_romank_partial_solve_wit_6 := p156_int_to_mini_romank_partial_solve_wit_6_pure -> p156_int_to_mini_romank_partial_solve_wit_6_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_7_pure := 
forall (number_pre: Z) (retval_2: Z) (chunk: (@list Z)) (retval_3: Z) (chunk_2: (@list Z)) (retval: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_3 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (retval_3 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval_2 retval chunk_2 )
  **  (CharArray.undef_seg retval_2 retval 64 )
  **  (CharArray.full retval_2 retval_3 chunk )
  **  (((retval_2 + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= retval) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 105) ” 
  &&  “ (105 <= 127) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 118) ” 
  &&  “ (118 <= 127) ” 
  &&  “ ((number_pre % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (number_pre % ( 10 ) )) ” 
  &&  “ ((retval + 4 ) < 64) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_7_aux := 
forall (number_pre: Z) (retval_2: Z) (chunk: (@list Z)) (retval_3: Z) (chunk_2: (@list Z)) (retval: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_3 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (retval_3 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval_2 retval chunk_2 )
  **  (CharArray.undef_seg retval_2 retval 64 )
  **  (CharArray.full retval_2 retval_3 chunk )
  **  (((retval_2 + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
|--
  “ (0 <= retval) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 105) ” 
  &&  “ (105 <= 127) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 118) ” 
  &&  “ (118 <= 127) ” 
  &&  “ ((number_pre % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (number_pre % ( 10 ) )) ” 
  &&  “ ((retval + 4 ) < 64) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_3 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (retval_3 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval_2 retval 64 )
  **  (CharArray.full retval_2 retval chunk_2 )
  **  (CharArray.full retval_2 retval_3 chunk )
  **  (((retval_2 + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
.

Definition p156_int_to_mini_romank_partial_solve_wit_7 := p156_int_to_mini_romank_partial_solve_wit_7_pure -> p156_int_to_mini_romank_partial_solve_wit_7_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_8_pure := 
forall (number_pre: Z) (retval_2: Z) (chunk: (@list Z)) (retval_3: Z) (chunk_2: (@list Z)) (retval: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_3 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (retval_3 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval_2 retval chunk_2 )
  **  (CharArray.undef_seg retval_2 retval 64 )
  **  (CharArray.full retval_2 retval_3 chunk )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "o" ) )) # Int  |-> (number_pre % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> ((number_pre ÷ 10 ) % ( 10 ) ))
  **  ((( &( "h" ) )) # Int  |-> ((number_pre ÷ 100 ) % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= retval) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 105) ” 
  &&  “ (105 <= 127) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 118) ” 
  &&  “ (118 <= 127) ” 
  &&  “ ((number_pre % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (number_pre % ( 10 ) )) ” 
  &&  “ ((retval + 4 ) < 64) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_8_aux := 
forall (number_pre: Z) (retval_2: Z) (chunk: (@list Z)) (retval_3: Z) (chunk_2: (@list Z)) (retval: Z) ,
  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_3 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (retval_3 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval_2 retval chunk_2 )
  **  (CharArray.undef_seg retval_2 retval 64 )
  **  (CharArray.full retval_2 retval_3 chunk )
|--
  “ (0 <= retval) ” 
  &&  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= 105) ” 
  &&  “ (105 <= 127) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 118) ” 
  &&  “ (118 <= 127) ” 
  &&  “ ((number_pre % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (number_pre % ( 10 ) )) ” 
  &&  “ ((retval + 4 ) < 64) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_3 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ (retval = (retval_3 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.undef_seg retval_2 retval 64 )
  **  (CharArray.full retval_2 retval chunk_2 )
  **  (CharArray.full retval_2 retval_3 chunk )
.

Definition p156_int_to_mini_romank_partial_solve_wit_8 := p156_int_to_mini_romank_partial_solve_wit_8_pure -> p156_int_to_mini_romank_partial_solve_wit_8_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_9 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) (chunk_3: (@list Z)) (retval_4: Z) ,
  “ (roman_digit 105 120 118 (number_pre % ( 10 ) ) chunk_3 ) ” 
  &&  “ (retval_3 <= retval_4) ” 
  &&  “ (retval_4 < 64) ” 
  &&  “ (retval_4 = (retval_3 + (Zlength (chunk_3)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_4 chunk_3 )
  **  (CharArray.undef_seg retval retval_4 64 )
  **  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.full retval retval_2 chunk )
|--
  “ (0 <= retval_4) ” 
  &&  “ (roman_digit 105 120 118 (number_pre % ( 10 ) ) chunk_3 ) ” 
  &&  “ (retval_3 <= retval_4) ” 
  &&  “ (retval_4 < 64) ” 
  &&  “ (retval_4 = (retval_3 + (Zlength (chunk_3)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (0 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre <> 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (((retval + (retval_4 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval retval_4 retval_4 64 )
  **  (CharArray.full retval retval_4 chunk_3 )
  **  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.full retval retval_2 chunk )
.

Definition p156_int_to_mini_romank_partial_solve_wit_10 := 
forall (number_pre: Z) (retval: Z) (chunk: (@list Z)) (retval_2: Z) (chunk_2: (@list Z)) (retval_3: Z) (chunk_3: (@list Z)) (retval_4: Z) ,
  “ (roman_digit 105 120 118 (number_pre % ( 10 ) ) chunk_3 ) ” 
  &&  “ (retval_3 <= retval_4) ” 
  &&  “ (retval_4 < 64) ” 
  &&  “ (retval_4 = (retval_3 + (Zlength (chunk_3)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (CharArray.full retval retval_4 chunk_3 )
  **  (CharArray.undef_seg retval retval_4 64 )
  **  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
|--
  “ (0 <= retval_4) ” 
  &&  “ (roman_digit 105 120 118 (number_pre % ( 10 ) ) chunk_3 ) ” 
  &&  “ (retval_3 <= retval_4) ” 
  &&  “ (retval_4 < 64) ” 
  &&  “ (retval_4 = (retval_3 + (Zlength (chunk_3)) )) ” 
  &&  “ (0 <= retval_3) ” 
  &&  “ (roman_digit 120 99 108 ((number_pre ÷ 10 ) % ( 10 ) ) chunk_2 ) ” 
  &&  “ (retval_2 <= retval_3) ” 
  &&  “ (retval_3 < 64) ” 
  &&  “ (retval_3 = (retval_2 + (Zlength (chunk_2)) )) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (roman_digit 99 109 100 ((number_pre ÷ 100 ) % ( 10 ) ) chunk ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 < 64) ” 
  &&  “ (retval_2 = (1 + (Zlength (chunk)) )) ” 
  &&  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (((retval + (retval_4 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval retval_4 retval_4 64 )
  **  (CharArray.full retval retval_4 chunk_3 )
  **  (CharArray.full retval retval_3 chunk_2 )
  **  (CharArray.full retval retval_2 chunk )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 109)
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_append_roman_digit_safety_wit_1 : append_roman_digit_safety_wit_1.
Axiom proof_of_append_roman_digit_safety_wit_2 : append_roman_digit_safety_wit_2.
Axiom proof_of_append_roman_digit_safety_wit_3 : append_roman_digit_safety_wit_3.
Axiom proof_of_append_roman_digit_safety_wit_4 : append_roman_digit_safety_wit_4.
Axiom proof_of_append_roman_digit_safety_wit_5 : append_roman_digit_safety_wit_5.
Axiom proof_of_append_roman_digit_safety_wit_6 : append_roman_digit_safety_wit_6.
Axiom proof_of_append_roman_digit_safety_wit_7 : append_roman_digit_safety_wit_7.
Axiom proof_of_append_roman_digit_safety_wit_8 : append_roman_digit_safety_wit_8.
Axiom proof_of_append_roman_digit_safety_wit_9 : append_roman_digit_safety_wit_9.
Axiom proof_of_append_roman_digit_safety_wit_10 : append_roman_digit_safety_wit_10.
Axiom proof_of_append_roman_digit_safety_wit_11 : append_roman_digit_safety_wit_11.
Axiom proof_of_append_roman_digit_safety_wit_12 : append_roman_digit_safety_wit_12.
Axiom proof_of_append_roman_digit_safety_wit_13 : append_roman_digit_safety_wit_13.
Axiom proof_of_append_roman_digit_safety_wit_14 : append_roman_digit_safety_wit_14.
Axiom proof_of_append_roman_digit_safety_wit_15 : append_roman_digit_safety_wit_15.
Axiom proof_of_append_roman_digit_safety_wit_16 : append_roman_digit_safety_wit_16.
Axiom proof_of_append_roman_digit_safety_wit_17 : append_roman_digit_safety_wit_17.
Axiom proof_of_append_roman_digit_safety_wit_18 : append_roman_digit_safety_wit_18.
Axiom proof_of_append_roman_digit_safety_wit_19 : append_roman_digit_safety_wit_19.
Axiom proof_of_append_roman_digit_safety_wit_20 : append_roman_digit_safety_wit_20.
Axiom proof_of_append_roman_digit_safety_wit_21 : append_roman_digit_safety_wit_21.
Axiom proof_of_append_roman_digit_safety_wit_22 : append_roman_digit_safety_wit_22.
Axiom proof_of_append_roman_digit_safety_wit_23 : append_roman_digit_safety_wit_23.
Axiom proof_of_append_roman_digit_safety_wit_24 : append_roman_digit_safety_wit_24.
Axiom proof_of_append_roman_digit_safety_wit_25 : append_roman_digit_safety_wit_25.
Axiom proof_of_append_roman_digit_safety_wit_26 : append_roman_digit_safety_wit_26.
Axiom proof_of_append_roman_digit_safety_wit_27 : append_roman_digit_safety_wit_27.
Axiom proof_of_append_roman_digit_safety_wit_28 : append_roman_digit_safety_wit_28.
Axiom proof_of_append_roman_digit_safety_wit_29 : append_roman_digit_safety_wit_29.
Axiom proof_of_append_roman_digit_safety_wit_30 : append_roman_digit_safety_wit_30.
Axiom proof_of_append_roman_digit_safety_wit_31 : append_roman_digit_safety_wit_31.
Axiom proof_of_append_roman_digit_safety_wit_32 : append_roman_digit_safety_wit_32.
Axiom proof_of_append_roman_digit_safety_wit_33 : append_roman_digit_safety_wit_33.
Axiom proof_of_append_roman_digit_safety_wit_34 : append_roman_digit_safety_wit_34.
Axiom proof_of_append_roman_digit_safety_wit_35 : append_roman_digit_safety_wit_35.
Axiom proof_of_append_roman_digit_safety_wit_36 : append_roman_digit_safety_wit_36.
Axiom proof_of_append_roman_digit_safety_wit_37 : append_roman_digit_safety_wit_37.
Axiom proof_of_append_roman_digit_safety_wit_38 : append_roman_digit_safety_wit_38.
Axiom proof_of_append_roman_digit_safety_wit_39 : append_roman_digit_safety_wit_39.
Axiom proof_of_append_roman_digit_safety_wit_40 : append_roman_digit_safety_wit_40.
Axiom proof_of_append_roman_digit_safety_wit_41 : append_roman_digit_safety_wit_41.
Axiom proof_of_append_roman_digit_safety_wit_42 : append_roman_digit_safety_wit_42.
Axiom proof_of_append_roman_digit_safety_wit_43 : append_roman_digit_safety_wit_43.
Axiom proof_of_append_roman_digit_safety_wit_44 : append_roman_digit_safety_wit_44.
Axiom proof_of_append_roman_digit_safety_wit_45 : append_roman_digit_safety_wit_45.
Axiom proof_of_append_roman_digit_safety_wit_46 : append_roman_digit_safety_wit_46.
Axiom proof_of_append_roman_digit_safety_wit_47 : append_roman_digit_safety_wit_47.
Axiom proof_of_append_roman_digit_safety_wit_48 : append_roman_digit_safety_wit_48.
Axiom proof_of_append_roman_digit_safety_wit_49 : append_roman_digit_safety_wit_49.
Axiom proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Axiom proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Axiom proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Axiom proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Axiom proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Axiom proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Axiom proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Axiom proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Axiom proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Axiom proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Axiom proof_of_append_roman_digit_partial_solve_wit_1 : append_roman_digit_partial_solve_wit_1.
Axiom proof_of_append_roman_digit_partial_solve_wit_2 : append_roman_digit_partial_solve_wit_2.
Axiom proof_of_append_roman_digit_partial_solve_wit_3 : append_roman_digit_partial_solve_wit_3.
Axiom proof_of_append_roman_digit_partial_solve_wit_4 : append_roman_digit_partial_solve_wit_4.
Axiom proof_of_append_roman_digit_partial_solve_wit_5 : append_roman_digit_partial_solve_wit_5.
Axiom proof_of_append_roman_digit_partial_solve_wit_6 : append_roman_digit_partial_solve_wit_6.
Axiom proof_of_append_roman_digit_partial_solve_wit_7 : append_roman_digit_partial_solve_wit_7.
Axiom proof_of_append_roman_digit_partial_solve_wit_8 : append_roman_digit_partial_solve_wit_8.
Axiom proof_of_append_roman_digit_partial_solve_wit_9 : append_roman_digit_partial_solve_wit_9.
Axiom proof_of_append_roman_digit_partial_solve_wit_10 : append_roman_digit_partial_solve_wit_10.
Axiom proof_of_append_roman_digit_partial_solve_wit_11 : append_roman_digit_partial_solve_wit_11.
Axiom proof_of_append_roman_digit_partial_solve_wit_12 : append_roman_digit_partial_solve_wit_12.
Axiom proof_of_append_roman_digit_partial_solve_wit_13 : append_roman_digit_partial_solve_wit_13.
Axiom proof_of_append_roman_digit_partial_solve_wit_14 : append_roman_digit_partial_solve_wit_14.
Axiom proof_of_append_roman_digit_partial_solve_wit_15 : append_roman_digit_partial_solve_wit_15.
Axiom proof_of_append_roman_digit_partial_solve_wit_16 : append_roman_digit_partial_solve_wit_16.
Axiom proof_of_append_roman_digit_partial_solve_wit_17 : append_roman_digit_partial_solve_wit_17.
Axiom proof_of_append_roman_digit_partial_solve_wit_18 : append_roman_digit_partial_solve_wit_18.
Axiom proof_of_append_roman_digit_partial_solve_wit_19 : append_roman_digit_partial_solve_wit_19.
Axiom proof_of_append_roman_digit_partial_solve_wit_20 : append_roman_digit_partial_solve_wit_20.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_1 : p156_int_to_mini_romank_safety_wit_1.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_2 : p156_int_to_mini_romank_safety_wit_2.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_3 : p156_int_to_mini_romank_safety_wit_3.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_4 : p156_int_to_mini_romank_safety_wit_4.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_5 : p156_int_to_mini_romank_safety_wit_5.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_6 : p156_int_to_mini_romank_safety_wit_6.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_7 : p156_int_to_mini_romank_safety_wit_7.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_8 : p156_int_to_mini_romank_safety_wit_8.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_9 : p156_int_to_mini_romank_safety_wit_9.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_10 : p156_int_to_mini_romank_safety_wit_10.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_11 : p156_int_to_mini_romank_safety_wit_11.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_12 : p156_int_to_mini_romank_safety_wit_12.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_13 : p156_int_to_mini_romank_safety_wit_13.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_14 : p156_int_to_mini_romank_safety_wit_14.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_15 : p156_int_to_mini_romank_safety_wit_15.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_16 : p156_int_to_mini_romank_safety_wit_16.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_17 : p156_int_to_mini_romank_safety_wit_17.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_18 : p156_int_to_mini_romank_safety_wit_18.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_19 : p156_int_to_mini_romank_safety_wit_19.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_20 : p156_int_to_mini_romank_safety_wit_20.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_21 : p156_int_to_mini_romank_safety_wit_21.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_22 : p156_int_to_mini_romank_safety_wit_22.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_23 : p156_int_to_mini_romank_safety_wit_23.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_24 : p156_int_to_mini_romank_safety_wit_24.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_25 : p156_int_to_mini_romank_safety_wit_25.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_26 : p156_int_to_mini_romank_safety_wit_26.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_27 : p156_int_to_mini_romank_safety_wit_27.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_28 : p156_int_to_mini_romank_safety_wit_28.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_29 : p156_int_to_mini_romank_safety_wit_29.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_30 : p156_int_to_mini_romank_safety_wit_30.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_31 : p156_int_to_mini_romank_safety_wit_31.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_32 : p156_int_to_mini_romank_safety_wit_32.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_33 : p156_int_to_mini_romank_safety_wit_33.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_34 : p156_int_to_mini_romank_safety_wit_34.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_35 : p156_int_to_mini_romank_safety_wit_35.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_36 : p156_int_to_mini_romank_safety_wit_36.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_37 : p156_int_to_mini_romank_safety_wit_37.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_38 : p156_int_to_mini_romank_safety_wit_38.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_39 : p156_int_to_mini_romank_safety_wit_39.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_40 : p156_int_to_mini_romank_safety_wit_40.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_41 : p156_int_to_mini_romank_safety_wit_41.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_42 : p156_int_to_mini_romank_safety_wit_42.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_43 : p156_int_to_mini_romank_safety_wit_43.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_44 : p156_int_to_mini_romank_safety_wit_44.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_45 : p156_int_to_mini_romank_safety_wit_45.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_46 : p156_int_to_mini_romank_safety_wit_46.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_47 : p156_int_to_mini_romank_safety_wit_47.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_48 : p156_int_to_mini_romank_safety_wit_48.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_49 : p156_int_to_mini_romank_safety_wit_49.
Axiom proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Axiom proof_of_p156_int_to_mini_romank_return_wit_2 : p156_int_to_mini_romank_return_wit_2.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_1_pure : p156_int_to_mini_romank_partial_solve_wit_1_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_1 : p156_int_to_mini_romank_partial_solve_wit_1.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_2 : p156_int_to_mini_romank_partial_solve_wit_2.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_3 : p156_int_to_mini_romank_partial_solve_wit_3.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_4 : p156_int_to_mini_romank_partial_solve_wit_4.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_5 : p156_int_to_mini_romank_partial_solve_wit_5.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_6_pure : p156_int_to_mini_romank_partial_solve_wit_6_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_6 : p156_int_to_mini_romank_partial_solve_wit_6.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_7_pure : p156_int_to_mini_romank_partial_solve_wit_7_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_7 : p156_int_to_mini_romank_partial_solve_wit_7.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_8_pure : p156_int_to_mini_romank_partial_solve_wit_8_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_8 : p156_int_to_mini_romank_partial_solve_wit_8.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_9 : p156_int_to_mini_romank_partial_solve_wit_9.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_10 : p156_int_to_mini_romank_partial_solve_wit_10.

End VC_Correct.
