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
Require Import p117_select_words.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function is_consonant_char -----*)

Definition is_consonant_char_safety_wit_1 := 
forall (ch_pre: Z) (PreH1 : (0 <= ch_pre)) (PreH2 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition is_consonant_char_safety_wit_2 := 
forall (ch_pre: Z) (PreH1 : (ch_pre >= 65)) (PreH2 : (0 <= ch_pre)) (PreH3 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition is_consonant_char_safety_wit_3 := 
forall (ch_pre: Z) (PreH1 : (ch_pre > 90)) (PreH2 : (ch_pre >= 65)) (PreH3 : (0 <= ch_pre)) (PreH4 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition is_consonant_char_safety_wit_4 := 
forall (ch_pre: Z) (PreH1 : (ch_pre < 65)) (PreH2 : (0 <= ch_pre)) (PreH3 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition is_consonant_char_safety_wit_5 := 
forall (ch_pre: Z) (PreH1 : (ch_pre >= 97)) (PreH2 : (ch_pre < 65)) (PreH3 : (0 <= ch_pre)) (PreH4 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_6 := 
forall (ch_pre: Z) (PreH1 : (ch_pre >= 97)) (PreH2 : (ch_pre > 90)) (PreH3 : (ch_pre >= 65)) (PreH4 : (0 <= ch_pre)) (PreH5 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition is_consonant_char_safety_wit_7 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <= 122)) (PreH2 : (ch_pre >= 97)) (PreH3 : (ch_pre > 90)) (PreH4 : (ch_pre >= 65)) (PreH5 : (0 <= ch_pre)) (PreH6 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition is_consonant_char_safety_wit_8 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <= 90)) (PreH2 : (ch_pre >= 65)) (PreH3 : (0 <= ch_pre)) (PreH4 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition is_consonant_char_safety_wit_9 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 65)) (PreH2 : (ch_pre <= 122)) (PreH3 : (ch_pre >= 97)) (PreH4 : (ch_pre > 90)) (PreH5 : (ch_pre >= 65)) (PreH6 : (0 <= ch_pre)) (PreH7 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_10 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 65)) (PreH2 : (ch_pre <= 90)) (PreH3 : (ch_pre >= 65)) (PreH4 : (0 <= ch_pre)) (PreH5 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition is_consonant_char_safety_wit_11 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 65)) (PreH2 : (ch_pre <= 122)) (PreH3 : (ch_pre >= 97)) (PreH4 : (ch_pre > 90)) (PreH5 : (ch_pre >= 65)) (PreH6 : (0 <= ch_pre)) (PreH7 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition is_consonant_char_safety_wit_12 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 69)) (PreH2 : (ch_pre <> 65)) (PreH3 : (ch_pre <= 122)) (PreH4 : (ch_pre >= 97)) (PreH5 : (ch_pre > 90)) (PreH6 : (ch_pre >= 65)) (PreH7 : (0 <= ch_pre)) (PreH8 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_13 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 69)) (PreH2 : (ch_pre <> 65)) (PreH3 : (ch_pre <= 90)) (PreH4 : (ch_pre >= 65)) (PreH5 : (0 <= ch_pre)) (PreH6 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition is_consonant_char_safety_wit_14 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 69)) (PreH2 : (ch_pre <> 65)) (PreH3 : (ch_pre <= 122)) (PreH4 : (ch_pre >= 97)) (PreH5 : (ch_pre > 90)) (PreH6 : (ch_pre >= 65)) (PreH7 : (0 <= ch_pre)) (PreH8 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition is_consonant_char_safety_wit_15 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) (PreH4 : (ch_pre <= 122)) (PreH5 : (ch_pre >= 97)) (PreH6 : (ch_pre > 90)) (PreH7 : (ch_pre >= 65)) (PreH8 : (0 <= ch_pre)) (PreH9 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_16 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) (PreH4 : (ch_pre <= 90)) (PreH5 : (ch_pre >= 65)) (PreH6 : (0 <= ch_pre)) (PreH7 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition is_consonant_char_safety_wit_17 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) (PreH4 : (ch_pre <= 122)) (PreH5 : (ch_pre >= 97)) (PreH6 : (ch_pre > 90)) (PreH7 : (ch_pre >= 65)) (PreH8 : (0 <= ch_pre)) (PreH9 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition is_consonant_char_safety_wit_18 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) (PreH5 : (ch_pre <= 122)) (PreH6 : (ch_pre >= 97)) (PreH7 : (ch_pre > 90)) (PreH8 : (ch_pre >= 65)) (PreH9 : (0 <= ch_pre)) (PreH10 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_19 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) (PreH5 : (ch_pre <= 90)) (PreH6 : (ch_pre >= 65)) (PreH7 : (0 <= ch_pre)) (PreH8 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition is_consonant_char_safety_wit_20 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) (PreH5 : (ch_pre <= 122)) (PreH6 : (ch_pre >= 97)) (PreH7 : (ch_pre > 90)) (PreH8 : (ch_pre >= 65)) (PreH9 : (0 <= ch_pre)) (PreH10 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition is_consonant_char_safety_wit_21 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) (PreH6 : (ch_pre <= 122)) (PreH7 : (ch_pre >= 97)) (PreH8 : (ch_pre > 90)) (PreH9 : (ch_pre >= 65)) (PreH10 : (0 <= ch_pre)) (PreH11 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_22 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) (PreH6 : (ch_pre <= 90)) (PreH7 : (ch_pre >= 65)) (PreH8 : (0 <= ch_pre)) (PreH9 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition is_consonant_char_safety_wit_23 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) (PreH6 : (ch_pre <= 122)) (PreH7 : (ch_pre >= 97)) (PreH8 : (ch_pre > 90)) (PreH9 : (ch_pre >= 65)) (PreH10 : (0 <= ch_pre)) (PreH11 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition is_consonant_char_safety_wit_24 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) (PreH7 : (ch_pre <= 90)) (PreH8 : (ch_pre >= 65)) (PreH9 : (0 <= ch_pre)) (PreH10 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_25 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) (PreH7 : (ch_pre <= 90)) (PreH8 : (ch_pre >= 65)) (PreH9 : (0 <= ch_pre)) (PreH10 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition is_consonant_char_safety_wit_26 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) (PreH7 : (ch_pre <= 122)) (PreH8 : (ch_pre >= 97)) (PreH9 : (ch_pre > 90)) (PreH10 : (ch_pre >= 65)) (PreH11 : (0 <= ch_pre)) (PreH12 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition is_consonant_char_safety_wit_27 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) (PreH8 : (ch_pre <= 90)) (PreH9 : (ch_pre >= 65)) (PreH10 : (0 <= ch_pre)) (PreH11 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_28 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) (PreH8 : (ch_pre <= 90)) (PreH9 : (ch_pre >= 65)) (PreH10 : (0 <= ch_pre)) (PreH11 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition is_consonant_char_safety_wit_29 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) (PreH8 : (ch_pre <= 122)) (PreH9 : (ch_pre >= 97)) (PreH10 : (ch_pre > 90)) (PreH11 : (ch_pre >= 65)) (PreH12 : (0 <= ch_pre)) (PreH13 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition is_consonant_char_safety_wit_30 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) (PreH9 : (ch_pre <= 90)) (PreH10 : (ch_pre >= 65)) (PreH11 : (0 <= ch_pre)) (PreH12 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_31 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) (PreH9 : (ch_pre <= 90)) (PreH10 : (ch_pre >= 65)) (PreH11 : (0 <= ch_pre)) (PreH12 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition is_consonant_char_safety_wit_32 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) (PreH9 : (ch_pre <= 122)) (PreH10 : (ch_pre >= 97)) (PreH11 : (ch_pre > 90)) (PreH12 : (ch_pre >= 65)) (PreH13 : (0 <= ch_pre)) (PreH14 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition is_consonant_char_safety_wit_33 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) (PreH10 : (ch_pre <= 90)) (PreH11 : (ch_pre >= 65)) (PreH12 : (0 <= ch_pre)) (PreH13 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_34 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) (PreH10 : (ch_pre <= 90)) (PreH11 : (ch_pre >= 65)) (PreH12 : (0 <= ch_pre)) (PreH13 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition is_consonant_char_safety_wit_35 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) (PreH10 : (ch_pre <= 122)) (PreH11 : (ch_pre >= 97)) (PreH12 : (ch_pre > 90)) (PreH13 : (ch_pre >= 65)) (PreH14 : (0 <= ch_pre)) (PreH15 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition is_consonant_char_safety_wit_36 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) (PreH11 : (ch_pre <= 90)) (PreH12 : (ch_pre >= 65)) (PreH13 : (0 <= ch_pre)) (PreH14 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ False ”
.

Definition is_consonant_char_safety_wit_37 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) (PreH11 : (ch_pre <= 90)) (PreH12 : (ch_pre >= 65)) (PreH13 : (0 <= ch_pre)) (PreH14 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_consonant_char_safety_wit_38 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) (PreH11 : (ch_pre <= 122)) (PreH12 : (ch_pre >= 97)) (PreH13 : (ch_pre > 90)) (PreH14 : (ch_pre >= 65)) (PreH15 : (0 <= ch_pre)) (PreH16 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_consonant_char_safety_wit_39 := 
forall (ch_pre: Z) (PreH1 : (ch_pre < 97)) (PreH2 : (ch_pre < 65)) (PreH3 : (0 <= ch_pre)) (PreH4 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_40 := 
forall (ch_pre: Z) (PreH1 : (ch_pre < 97)) (PreH2 : (ch_pre > 90)) (PreH3 : (ch_pre >= 65)) (PreH4 : (0 <= ch_pre)) (PreH5 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_41 := 
forall (ch_pre: Z) (PreH1 : (ch_pre > 122)) (PreH2 : (ch_pre >= 97)) (PreH3 : (ch_pre > 90)) (PreH4 : (ch_pre >= 65)) (PreH5 : (0 <= ch_pre)) (PreH6 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_42 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) (PreH11 : (ch_pre <= 122)) (PreH12 : (ch_pre >= 97)) (PreH13 : (ch_pre > 90)) (PreH14 : (ch_pre >= 65)) (PreH15 : (0 <= ch_pre)) (PreH16 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_43 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) (PreH9 : (ch_pre <= 122)) (PreH10 : (ch_pre >= 97)) (PreH11 : (ch_pre > 90)) (PreH12 : (ch_pre >= 65)) (PreH13 : (0 <= ch_pre)) (PreH14 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_44 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) (PreH7 : (ch_pre <= 122)) (PreH8 : (ch_pre >= 97)) (PreH9 : (ch_pre > 90)) (PreH10 : (ch_pre >= 65)) (PreH11 : (0 <= ch_pre)) (PreH12 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_45 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) (PreH5 : (ch_pre <= 90)) (PreH6 : (ch_pre >= 65)) (PreH7 : (0 <= ch_pre)) (PreH8 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_46 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 69)) (PreH2 : (ch_pre <> 65)) (PreH3 : (ch_pre <= 90)) (PreH4 : (ch_pre >= 65)) (PreH5 : (0 <= ch_pre)) (PreH6 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_47 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 65)) (PreH2 : (ch_pre <= 90)) (PreH3 : (ch_pre >= 65)) (PreH4 : (0 <= ch_pre)) (PreH5 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_48 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) (PreH4 : (ch_pre <= 90)) (PreH5 : (ch_pre >= 65)) (PreH6 : (0 <= ch_pre)) (PreH7 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_49 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) (PreH6 : (ch_pre <= 90)) (PreH7 : (ch_pre >= 65)) (PreH8 : (0 <= ch_pre)) (PreH9 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_50 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) (PreH8 : (ch_pre <= 122)) (PreH9 : (ch_pre >= 97)) (PreH10 : (ch_pre > 90)) (PreH11 : (ch_pre >= 65)) (PreH12 : (0 <= ch_pre)) (PreH13 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_safety_wit_51 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) (PreH10 : (ch_pre <= 122)) (PreH11 : (ch_pre >= 97)) (PreH12 : (ch_pre > 90)) (PreH13 : (ch_pre >= 65)) (PreH14 : (0 <= ch_pre)) (PreH15 : (ch_pre <= 127)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_consonant_char_return_wit_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre < 97)) (PreH2 : (ch_pre < 65)) (PreH3 : (0 <= ch_pre)) (PreH4 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_2 := 
forall (ch_pre: Z) (PreH1 : (ch_pre < 97)) (PreH2 : (ch_pre > 90)) (PreH3 : (ch_pre >= 65)) (PreH4 : (0 <= ch_pre)) (PreH5 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_3 := 
forall (ch_pre: Z) (PreH1 : (ch_pre > 122)) (PreH2 : (ch_pre >= 97)) (PreH3 : (ch_pre > 90)) (PreH4 : (ch_pre >= 65)) (PreH5 : (0 <= ch_pre)) (PreH6 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_4 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) (PreH11 : (ch_pre <= 122)) (PreH12 : (ch_pre >= 97)) (PreH13 : (ch_pre > 90)) (PreH14 : (ch_pre >= 65)) (PreH15 : (0 <= ch_pre)) (PreH16 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_5 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) (PreH9 : (ch_pre <= 122)) (PreH10 : (ch_pre >= 97)) (PreH11 : (ch_pre > 90)) (PreH12 : (ch_pre >= 65)) (PreH13 : (0 <= ch_pre)) (PreH14 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_6 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) (PreH7 : (ch_pre <= 122)) (PreH8 : (ch_pre >= 97)) (PreH9 : (ch_pre > 90)) (PreH10 : (ch_pre >= 65)) (PreH11 : (0 <= ch_pre)) (PreH12 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_7 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) (PreH5 : (ch_pre <= 90)) (PreH6 : (ch_pre >= 65)) (PreH7 : (0 <= ch_pre)) (PreH8 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_8 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 69)) (PreH2 : (ch_pre <> 65)) (PreH3 : (ch_pre <= 90)) (PreH4 : (ch_pre >= 65)) (PreH5 : (0 <= ch_pre)) (PreH6 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_9 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 65)) (PreH2 : (ch_pre <= 90)) (PreH3 : (ch_pre >= 65)) (PreH4 : (0 <= ch_pre)) (PreH5 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_10 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) (PreH4 : (ch_pre <= 90)) (PreH5 : (ch_pre >= 65)) (PreH6 : (0 <= ch_pre)) (PreH7 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_11 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) (PreH6 : (ch_pre <= 90)) (PreH7 : (ch_pre >= 65)) (PreH8 : (0 <= ch_pre)) (PreH9 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_12 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) (PreH8 : (ch_pre <= 122)) (PreH9 : (ch_pre >= 97)) (PreH10 : (ch_pre > 90)) (PreH11 : (ch_pre >= 65)) (PreH12 : (0 <= ch_pre)) (PreH13 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_13 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) (PreH10 : (ch_pre <= 122)) (PreH11 : (ch_pre >= 97)) (PreH12 : (ch_pre > 90)) (PreH13 : (ch_pre >= 65)) (PreH14 : (0 <= ch_pre)) (PreH15 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_14 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) (PreH11 : (ch_pre <= 90)) (PreH12 : (ch_pre >= 65)) (PreH13 : (0 <= ch_pre)) (PreH14 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

Definition is_consonant_char_return_wit_15 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) (PreH11 : (ch_pre <= 122)) (PreH12 : (ch_pre >= 97)) (PreH13 : (ch_pre > 90)) (PreH14 : (ch_pre >= 65)) (PreH15 : (0 <= ch_pre)) (PreH16 : (ch_pre <= 127)) ,
  TT && emp 
|--
  (“ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 = 0) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = false) ”
  &&  emp)
  ||
  (“ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((is_consonant_z_117 (ch_pre)) = true) ”
  &&  emp)
.

(*----- Function select_words -----*)

Definition select_words_safety_wit_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_117_pre_z str_l )) ,
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_117_pre_z str_l )) ,
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_3 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_117_pre_z str_l )) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_4 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_117_pre_z str_l )) ,
  ((( &( "numc" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_5 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_117_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_6 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_117_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition select_words_safety_wit_7 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_117_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_8 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_9 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_10 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_11 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "addc" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_12 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> 0)
  **  ((( &( "addc" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_13 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= addc)) (PreH23 : (addc <= 1)) (PreH24 : (0 <= w)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition select_words_safety_wit_14 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : (out_size <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= n)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (0 <= w)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_15 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition select_words_safety_wit_16 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition select_words_safety_wit_17 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_18 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (len = (i - start ))) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.undef_full w (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_19 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH20 : (numc = need_pre)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows)))) (PreH23 : (out_size <= i)) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) (PreH30 : (w <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition select_words_safety_wit_20 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH21 : (numc = need_pre)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows)))) (PreH24 : (out_size <= i)) (PreH25 : (0 <= ch)) (PreH26 : (ch <= 127)) (PreH27 : (0 <= addc)) (PreH28 : (addc <= 1)) (PreH29 : (out <> 0)) (PreH30 : (data <> 0)) (PreH31 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition select_words_safety_wit_21 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH20 : (numc = need_pre)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows)))) (PreH23 : (out_size <= i)) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) (PreH30 : (w <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_22 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition select_words_safety_wit_23 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_24 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_25 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_26 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_27 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_28 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_29 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_30 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_31 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_32 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : (out_size <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= n)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (0 <= w)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_33 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_34 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 0)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start < 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= need_pre)) (PreH10 : (need_pre < INT_MAX)) (PreH11 : (valid_string str_l )) (PreH12 : (all_ascii str_l )) (PreH13 : (valid_select_words_input_117 str_l )) (PreH14 : (problem_117_pre_z str_l )) (PreH15 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (0 <= n)) (PreH18 : (n < INT_MAX)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows)))) (PreH24 : (out_size <= i)) (PreH25 : (0 <= ch)) (PreH26 : (ch <= 127)) (PreH27 : (0 <= len)) (PreH28 : (len <= n)) (PreH29 : (0 <= addc)) (PreH30 : (addc <= 1)) (PreH31 : (0 <= w)) (PreH32 : (out <> 0)) (PreH33 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_35 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 1)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start < 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= need_pre)) (PreH10 : (need_pre < INT_MAX)) (PreH11 : (valid_string str_l )) (PreH12 : (all_ascii str_l )) (PreH13 : (valid_select_words_input_117 str_l )) (PreH14 : (problem_117_pre_z str_l )) (PreH15 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (0 <= n)) (PreH18 : (n < INT_MAX)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows)))) (PreH24 : (out_size <= i)) (PreH25 : (0 <= ch)) (PreH26 : (ch <= 127)) (PreH27 : (0 <= len)) (PreH28 : (len <= n)) (PreH29 : (0 <= addc)) (PreH30 : (addc <= 1)) (PreH31 : (0 <= w)) (PreH32 : (out <> 0)) (PreH33 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_36 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 0)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start >= 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= need_pre)) (PreH10 : (need_pre < INT_MAX)) (PreH11 : (valid_string str_l )) (PreH12 : (all_ascii str_l )) (PreH13 : (valid_select_words_input_117 str_l )) (PreH14 : (problem_117_pre_z str_l )) (PreH15 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (0 <= n)) (PreH18 : (n < INT_MAX)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows)))) (PreH24 : (out_size <= i)) (PreH25 : (0 <= ch)) (PreH26 : (ch <= 127)) (PreH27 : (0 <= len)) (PreH28 : (len <= n)) (PreH29 : (0 <= addc)) (PreH30 : (addc <= 1)) (PreH31 : (0 <= w)) (PreH32 : (out <> 0)) (PreH33 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_37 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 1)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start >= 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= need_pre)) (PreH10 : (need_pre < INT_MAX)) (PreH11 : (valid_string str_l )) (PreH12 : (all_ascii str_l )) (PreH13 : (valid_select_words_input_117 str_l )) (PreH14 : (problem_117_pre_z str_l )) (PreH15 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (0 <= n)) (PreH18 : (n < INT_MAX)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows)))) (PreH24 : (out_size <= i)) (PreH25 : (0 <= ch)) (PreH26 : (ch <= 127)) (PreH27 : (0 <= len)) (PreH28 : (len <= n)) (PreH29 : (0 <= addc)) (PreH30 : (addc <= 1)) (PreH31 : (0 <= w)) (PreH32 : (out <> 0)) (PreH33 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_38 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ False ”
.

Definition select_words_safety_wit_39 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ False ”
.

Definition select_words_safety_wit_40 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ False ”
.

Definition select_words_safety_wit_41 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ False ”
.

Definition select_words_safety_wit_42 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition select_words_safety_wit_43 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numc + 1 )) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numc + 1 )) ”
).

Definition select_words_safety_wit_43_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_43_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((INT_MIN) <= (numc + 1 )) ”
.

Definition select_words_safety_wit_44 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (n: Z) (i: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (numc: Z) (start: Z) (out_size: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)))))) (PreH23 : (out_size <= (i + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_45 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (n: Z) (i: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (numc: Z) (start: Z) (out_size: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)))))) (PreH23 : (out_size <= (i + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_46 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (n: Z) (i: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (numc: Z) (start: Z) (out_size: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)))))) (PreH23 : (out_size <= (i + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_47 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (n: Z) (i: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (numc: Z) (start: Z) (out_size: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)))))) (PreH23 : (out_size <= (i + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_48 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH12 : (0 <= out_size)) (PreH13 : (out_size = (Zlength (rows)))) (PreH14 : (out_size <= n)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= addc)) (PreH20 : (addc <= 1)) (PreH21 : (0 <= w)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_49 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition select_words_safety_wit_50 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
.

Definition select_words_safety_wit_51 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_52 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= start)) (PreH12 : (start < n)) (PreH13 : (len = (n - start ))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH15 : (numc = need_pre)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : (out_size <= n)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (w <> 0)) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.undef_full w (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_53 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= k)) (PreH16 : (k <= len)) (PreH17 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH18 : (numc = need_pre)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size <= n)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) (PreH28 : (w <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition select_words_safety_wit_54 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= k)) (PreH17 : (k <= len)) (PreH18 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= n)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition select_words_safety_wit_55 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= k)) (PreH16 : (k <= len)) (PreH17 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH18 : (numc = need_pre)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size <= n)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) (PreH28 : (w <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_56 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition select_words_safety_wit_57 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_58 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_59 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_60 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_61 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_62 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_entail_wit_1 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (select_scan_state_117 str_l 0 (-1) 0 need_pre rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (rows))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  TT && emp 
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (select_scan_state_117 str_l 0 (-1) 0 need_pre rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (rows))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ”
  &&  (select_words_rows_heap_117 (@nil Z) rows )
).

Definition select_words_entail_wit_2 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows_2: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (numc = need_pre)) (PreH4 : (start >= 0)) (PreH5 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH6 : (i < n)) (PreH7 : (0 <= need_pre)) (PreH8 : (need_pre < INT_MAX)) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_select_words_input_117 str_l )) (PreH12 : (problem_117_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (0 <= n)) (PreH16 : (n < INT_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= n)) (PreH27 : (0 <= addc)) (PreH28 : (addc <= 1)) (PreH29 : (0 <= w)) (PreH30 : (out <> 0)) (PreH31 : (data <> 0)) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows_2: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (numc = need_pre)) (PreH4 : (start >= 0)) (PreH5 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH6 : (i < n)) (PreH7 : (0 <= need_pre)) (PreH8 : (need_pre < INT_MAX)) (PreH9 : (valid_string str_l )) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_select_words_input_117 str_l )) (PreH12 : (problem_117_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (0 <= n)) (PreH16 : (n < INT_MAX)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= n)) (PreH27 : (0 <= addc)) (PreH28 : (addc <= 1)) (PreH29 : (0 <= w)) (PreH30 : (out <> 0)) (PreH31 : (data <> 0)) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
).

Definition select_words_entail_wit_3 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (len = (i - start ))) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
  **  (CharArray.undef_full w (len + 1 ) )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w 0 (word_payload_117 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg w 0 (len + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (len = (i - start ))) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH18 : (numc = need_pre)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows_2)))) (PreH21 : (out_size <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) (PreH28 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
  **  (CharArray.undef_full w (len + 1 ) )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((word_payload_117 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (CharArray.undef_full w (len + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
).

Definition select_words_entail_wit_4 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows_2: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH21 : (numc = need_pre)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows_2)))) (PreH24 : (out_size <= i)) (PreH25 : (0 <= ch)) (PreH26 : (ch <= 127)) (PreH27 : (0 <= addc)) (PreH28 : (addc <= 1)) (PreH29 : (out <> 0)) (PreH30 : (data <> 0)) (PreH31 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (k + 1 ) (word_payload_117 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows_2: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH21 : (numc = need_pre)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows_2)))) (PreH24 : (out_size <= i)) (PreH25 : (0 <= ch)) (PreH26 : (ch <= 127)) (PreH27 : (0 <= addc)) (PreH28 : (addc <= 1)) (PreH29 : (out <> 0)) (PreH30 : (data <> 0)) (PreH31 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_117 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 rows )
).

Definition select_words_entail_wit_5 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows_2: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH21 : (numc = need_pre)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows_2)))) (PreH24 : (out_size <= i)) (PreH25 : (0 <= ch)) (PreH26 : (ch <= 127)) (PreH27 : (0 <= addc)) (PreH28 : (addc <= 1)) (PreH29 : (out <> 0)) (PreH30 : (data <> 0)) (PreH31 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows_2: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : (len = (i - start ))) (PreH19 : (0 <= k)) (PreH20 : (k <= len)) (PreH21 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH22 : (numc = need_pre)) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows_2)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= addc)) (PreH29 : (addc <= 1)) (PreH30 : (out <> 0)) (PreH31 : (data <> 0)) (PreH32 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
).

Definition select_words_entail_wit_6 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ ((out_size + 1 ) = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ (0 <= w) ”
  &&  (select_words_rows_heap_117 (app (output_ptrs_2) ((cons (w) ((@nil Z))))) (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
).

Definition select_words_entail_wit_6_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ ((out_size + 1 ) = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ”
.

Definition select_words_entail_wit_6_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
.

Definition select_words_entail_wit_6_split_goal_3 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ (0 <= w) ”
.

Definition select_words_entail_wit_6_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (len = (i - start ))) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  (select_words_rows_heap_117 (app (output_ptrs_2) ((cons (w) ((@nil Z))))) (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
.

Definition select_words_entail_wit_7 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= need_pre)) (PreH7 : (need_pre < INT_MAX)) (PreH8 : (valid_string str_l )) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_select_words_input_117 str_l )) (PreH11 : (problem_117_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (0 <= n)) (PreH15 : (n < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= n)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (0 <= w)) (PreH29 : (out <> 0)) (PreH30 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
).

Definition select_words_entail_wit_7_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= need_pre)) (PreH7 : (need_pre < INT_MAX)) (PreH8 : (valid_string str_l )) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_select_words_input_117 str_l )) (PreH11 : (problem_117_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (0 <= n)) (PreH15 : (n < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= n)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (0 <= w)) (PreH29 : (out <> 0)) (PreH30 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ”
.

Definition select_words_entail_wit_7_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= need_pre)) (PreH7 : (need_pre < INT_MAX)) (PreH8 : (valid_string str_l )) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_select_words_input_117 str_l )) (PreH11 : (problem_117_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (0 <= n)) (PreH15 : (n < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= n)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (0 <= w)) (PreH29 : (out <> 0)) (PreH30 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
.

Definition select_words_entail_wit_7_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= need_pre)) (PreH7 : (need_pre < INT_MAX)) (PreH8 : (valid_string str_l )) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_select_words_input_117 str_l )) (PreH11 : (problem_117_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (0 <= n)) (PreH15 : (n < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= n)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (0 <= w)) (PreH29 : (out <> 0)) (PreH30 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
.

Definition select_words_entail_wit_8 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
).

Definition select_words_entail_wit_8_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ”
.

Definition select_words_entail_wit_8_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
.

Definition select_words_entail_wit_8_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
.

Definition select_words_entail_wit_9_1 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
).

Definition select_words_entail_wit_9_1_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ”
.

Definition select_words_entail_wit_9_1_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
.

Definition select_words_entail_wit_9_1_split_goal_3 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_entail_wit_9_1_split_goal_4 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_entail_wit_9_1_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
.

Definition select_words_entail_wit_9_2 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
).

Definition select_words_entail_wit_9_2_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ”
.

Definition select_words_entail_wit_9_2_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (select_scan_state_117 str_l (i + 1 ) i 0 need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
.

Definition select_words_entail_wit_9_2_split_goal_3 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_entail_wit_9_2_split_goal_4 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_entail_wit_9_2_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
.

Definition select_words_entail_wit_9_3 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start (numc + 1 ) need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start (numc + 1 ) need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
).

Definition select_words_entail_wit_9_3_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ”
.

Definition select_words_entail_wit_9_3_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (select_scan_state_117 str_l (i + 1 ) start (numc + 1 ) need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
.

Definition select_words_entail_wit_9_3_split_goal_3 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_entail_wit_9_3_split_goal_4 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_entail_wit_9_3_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
.

Definition select_words_entail_wit_9_4 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i (0 + 1 ) need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i (0 + 1 ) need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
).

Definition select_words_entail_wit_9_4_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre))))) ”
.

Definition select_words_entail_wit_9_4_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (select_scan_state_117 str_l (i + 1 ) i (0 + 1 ) need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) ) ”
.

Definition select_words_entail_wit_9_4_split_goal_3 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_entail_wit_9_4_split_goal_4 := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_entail_wit_9_4_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= need_pre)) (PreH11 : (need_pre < INT_MAX)) (PreH12 : (valid_string str_l )) (PreH13 : (all_ascii str_l )) (PreH14 : (valid_select_words_input_117 str_l )) (PreH15 : (problem_117_pre_z str_l )) (PreH16 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH17 : (n = (string_length (str_l)))) (PreH18 : (0 <= n)) (PreH19 : (n < INT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH23 : (0 <= out_size)) (PreH24 : (out_size = (Zlength (rows)))) (PreH25 : (out_size <= i)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len <= n)) (PreH30 : (0 <= addc)) (PreH31 : (addc <= 1)) (PreH32 : (0 <= w)) (PreH33 : (out <> 0)) (PreH34 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
.

Definition select_words_entail_wit_10_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (numc: Z) (start: Z) (out_size: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)))))) (PreH23 : (out_size <= (i + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
.

Definition select_words_entail_wit_10_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (numc: Z) (start: Z) (out_size: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)))))) (PreH23 : (out_size <= (i + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
.

Definition select_words_entail_wit_10_3 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (numc: Z) (start: Z) (out_size: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)))))) (PreH23 : (out_size <= (i + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
.

Definition select_words_entail_wit_10_4 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (n: Z) (i: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (numc: Z) (start: Z) (out_size: Z) (out: Z) (data: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l (i + 1 ) start numc need_pre (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)))))) (PreH23 : (out_size <= (i + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 (select_completed_rows_117 (str_l) ((i + 1 )) (need_pre)) )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
.

Definition select_words_entail_wit_11 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows_2: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows_2)))) (PreH17 : (out_size <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= addc)) (PreH23 : (addc <= 1)) (PreH24 : (0 <= w)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows_2: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (i >= n)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (select_scan_state_117 str_l i start numc need_pre rows_2 )) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : (out_size <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= n)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (0 <= w)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 rows )
).

Definition select_words_entail_wit_12 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (numc = need_pre)) (PreH4 : (start >= 0)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (select_scan_state_117 str_l n start numc need_pre rows_2 )) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : (out_size <= n)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= n)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (0 <= w)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (numc = need_pre)) (PreH4 : (start >= 0)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (select_scan_state_117 str_l n start numc need_pre rows_2 )) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : (out_size <= n)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= n)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (0 <= w)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
).

Definition select_words_entail_wit_13 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= start)) (PreH12 : (start < n)) (PreH13 : (len = (n - start ))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre rows_2 )) (PreH15 : (numc = need_pre)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : (out_size <= n)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
  **  (CharArray.undef_full w (len + 1 ) )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w 0 (word_payload_117 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg w 0 (len + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (select_scan_state_117 str_l n start numc need_pre rows_2 )) (PreH16 : (numc = need_pre)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : (out_size <= n)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= addc)) (PreH23 : (addc <= 1)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
  **  (CharArray.undef_full w (len + 1 ) )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((word_payload_117 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (CharArray.undef_full w (len + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
).

Definition select_words_entail_wit_14 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows_2: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= k)) (PreH17 : (k <= len)) (PreH18 : (select_scan_state_117 str_l n start numc need_pre rows_2 )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size <= n)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (k + 1 ) (word_payload_117 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows_2: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= k)) (PreH17 : (k <= len)) (PreH18 : (select_scan_state_117 str_l n start numc need_pre rows_2 )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size <= n)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_117 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 rows )
).

Definition select_words_entail_wit_15 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows_2: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= k)) (PreH17 : (k <= len)) (PreH18 : (select_scan_state_117 str_l n start numc need_pre rows_2 )) (PreH19 : (numc = need_pre)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size <= n)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (output_ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows_2: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (select_scan_state_117 str_l n start numc need_pre rows_2 )) (PreH20 : (numc = need_pre)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows_2)))) (PreH23 : (out_size <= n)) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) (PreH30 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_117 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
).

Definition select_words_entail_wit_16_1 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (start < 0)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH13 : (0 <= out_size)) (PreH14 : (out_size = (Zlength (rows)))) (PreH15 : (out_size <= n)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= addc)) (PreH21 : (addc <= 1)) (PreH22 : (0 <= w)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (numc = 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre (select_output_rows_117 (str_l) (need_pre)) ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ” 
  &&  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_output_rows_117 (str_l) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out_size = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre (select_output_rows_117 (str_l) (need_pre)) ) ” 
  &&  “ (numc = 0) ” 
  &&  “ (start = (-1)) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 (select_output_rows_117 (str_l) (need_pre)) )
).

Definition select_words_entail_wit_16_1_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ”
.

Definition select_words_entail_wit_16_1_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ”
.

Definition select_words_entail_wit_16_1_split_goal_3 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (select_scan_state_117 str_l n start numc need_pre (select_output_rows_117 (str_l) (need_pre)) ) ”
.

Definition select_words_entail_wit_16_1_split_goal_4 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (numc = 0) ”
.

Definition select_words_entail_wit_16_1_split_goal_5 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (start = (-1)) ”
.

Definition select_words_entail_wit_16_1_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  (select_words_rows_heap_117 output_ptrs_2 (select_output_rows_117 (str_l) (need_pre)) )
.

Definition select_words_entail_wit_16_2 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l n (-1) 0 need_pre (select_output_rows_117 (str_l) (need_pre)) ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ” 
  &&  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_output_rows_117 (str_l) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size <= n)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= addc)) (PreH23 : (addc <= 1)) (PreH24 : (0 <= w)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out_size = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l n (-1) 0 need_pre (select_output_rows_117 (str_l) (need_pre)) ) ”
  &&  (select_words_rows_heap_117 output_ptrs_2 (select_output_rows_117 (str_l) (need_pre)) )
).

Definition select_words_entail_wit_16_2_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size <= n)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= addc)) (PreH23 : (addc <= 1)) (PreH24 : (0 <= w)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ”
.

Definition select_words_entail_wit_16_2_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size <= n)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= addc)) (PreH23 : (addc <= 1)) (PreH24 : (0 <= w)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (out_size = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ”
.

Definition select_words_entail_wit_16_2_split_goal_3 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size <= n)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= addc)) (PreH23 : (addc <= 1)) (PreH24 : (0 <= w)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  “ (select_scan_state_117 str_l n (-1) 0 need_pre (select_output_rows_117 (str_l) (need_pre)) ) ”
.

Definition select_words_entail_wit_16_2_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size <= n)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= addc)) (PreH23 : (addc <= 1)) (PreH24 : (0 <= w)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
|--
  (select_words_rows_heap_117 output_ptrs_2 (select_output_rows_117 (str_l) (need_pre)) )
.

Definition select_words_entail_wit_16_3 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (select_scan_state_117 str_l n (-1) 0 need_pre (select_output_rows_117 (str_l) (need_pre)) ) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ” 
  &&  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_output_rows_117 (str_l) (need_pre)) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ” 
  &&  “ (select_scan_state_117 str_l n (-1) 0 need_pre (select_output_rows_117 (str_l) (need_pre)) ) ” 
  &&  “ (0 <= w) ”
  &&  (select_words_rows_heap_117 (app (output_ptrs_2) ((cons (w) ((@nil Z))))) (select_output_rows_117 (str_l) (need_pre)) )
).

Definition select_words_entail_wit_16_3_split_goal_1 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 )) ”
.

Definition select_words_entail_wit_16_3_split_goal_2 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ ((out_size + 1 ) = (Zlength ((select_output_rows_117 (str_l) (need_pre))))) ”
.

Definition select_words_entail_wit_16_3_split_goal_3 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ (select_scan_state_117 str_l n (-1) 0 need_pre (select_output_rows_117 (str_l) (need_pre)) ) ”
.

Definition select_words_entail_wit_16_3_split_goal_4 := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ (0 <= w) ”
.

Definition select_words_entail_wit_16_3_split_goal_spatial := 
forall (need_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= n)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  (select_words_rows_heap_117 output_ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  (select_words_rows_heap_117 (app (output_ptrs_2) ((cons (w) ((@nil Z))))) (select_output_rows_117 (str_l) (need_pre)) )
.

Definition select_words_return_wit_1 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (numc: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out_size: Z) (out: Z) (data_2: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (start = (-1))) (PreH12 : (numc = 0)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= addc)) (PreH18 : (addc <= 1)) (PreH19 : (0 <= w)) (PreH20 : (select_scan_state_117 str_l n start numc need_pre (select_output_rows_117 (str_l) (need_pre)) )) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength ((select_output_rows_117 (str_l) (need_pre)))))) (PreH23 : ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 ))) (PreH24 : (out <> 0)) (PreH25 : (data_2 <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data_2 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 (select_output_rows_117 (str_l) (need_pre)) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_117_spec_z str_l need_pre output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (n: Z) (start: Z) (numc: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out_size: Z) (out: Z) (data_2: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (start = (-1))) (PreH13 : (numc = 0)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= addc)) (PreH19 : (addc <= 1)) (PreH20 : (0 <= w)) (PreH21 : (select_scan_state_117 str_l n start numc need_pre (select_output_rows_117 (str_l) (need_pre)) )) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength ((select_output_rows_117 (str_l) (need_pre)))))) (PreH24 : ((Zlength ((select_output_rows_117 (str_l) (need_pre)))) <= ((string_length (str_l)) + 1 ))) (PreH25 : (out <> 0)) (PreH26 : (data_2 <> 0)) ,
  (PtrArray.seg data_2 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 (select_output_rows_117 (str_l) (need_pre)) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_117_spec_z str_l need_pre output_rows ) ”
  &&  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_partial_solve_wit_1_pure := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_117_pre_z str_l )) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ”
.

Definition select_words_partial_solve_wit_1_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_117_pre_z str_l )) ,
  (store_string s_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_117_pre_z str_l ) ”
  &&  (store_string s_pre str_l )
.

Definition select_words_partial_solve_wit_1 := select_words_partial_solve_wit_1_pure -> select_words_partial_solve_wit_1_aux.

Definition select_words_partial_solve_wit_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str_l)))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_117_pre_z str_l )) ,
  (store_string s_pre str_l )
|--
  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_117_pre_z str_l ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
.

Definition select_words_partial_solve_wit_3_pure := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_117_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= (retval + 1 )) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition select_words_partial_solve_wit_3_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_117_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  “ (0 <= (retval + 1 )) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_117_pre_z str_l ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
.

Definition select_words_partial_solve_wit_3 := select_words_partial_solve_wit_3_pure -> select_words_partial_solve_wit_3_aux.

Definition select_words_partial_solve_wit_4_pure := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (numc <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (need_pre <= INT_MAX)) (PreH10 : (addc >= INT_MIN)) (PreH11 : ((i - start ) >= INT_MIN)) (PreH12 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (start >= INT_MIN)) (PreH15 : (numc >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (need_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (numc = need_pre)) (PreH21 : (start >= 0)) (PreH22 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH23 : (i < n)) (PreH24 : (0 <= need_pre)) (PreH25 : (need_pre < INT_MAX)) (PreH26 : (valid_string str_l )) (PreH27 : (all_ascii str_l )) (PreH28 : (valid_select_words_input_117 str_l )) (PreH29 : (problem_117_pre_z str_l )) (PreH30 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH31 : (n = (string_length (str_l)))) (PreH32 : (0 <= n)) (PreH33 : (n < INT_MAX)) (PreH34 : (0 <= i)) (PreH35 : (i <= n)) (PreH36 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH37 : (0 <= out_size)) (PreH38 : (out_size = (Zlength (rows)))) (PreH39 : (out_size <= i)) (PreH40 : (0 <= ch)) (PreH41 : (ch <= 127)) (PreH42 : (0 <= len)) (PreH43 : (len <= n)) (PreH44 : (0 <= addc)) (PreH45 : (addc <= 1)) (PreH46 : (0 <= w)) (PreH47 : (out <> 0)) (PreH48 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
).

Definition select_words_partial_solve_wit_4_pure_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (numc <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (need_pre <= INT_MAX)) (PreH10 : (addc >= INT_MIN)) (PreH11 : ((i - start ) >= INT_MIN)) (PreH12 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (start >= INT_MIN)) (PreH15 : (numc >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (need_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (numc = need_pre)) (PreH21 : (start >= 0)) (PreH22 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH23 : (i < n)) (PreH24 : (0 <= need_pre)) (PreH25 : (need_pre < INT_MAX)) (PreH26 : (valid_string str_l )) (PreH27 : (all_ascii str_l )) (PreH28 : (valid_select_words_input_117 str_l )) (PreH29 : (problem_117_pre_z str_l )) (PreH30 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH31 : (n = (string_length (str_l)))) (PreH32 : (0 <= n)) (PreH33 : (n < INT_MAX)) (PreH34 : (0 <= i)) (PreH35 : (i <= n)) (PreH36 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH37 : (0 <= out_size)) (PreH38 : (out_size = (Zlength (rows)))) (PreH39 : (out_size <= i)) (PreH40 : (0 <= ch)) (PreH41 : (ch <= 127)) (PreH42 : (0 <= len)) (PreH43 : (len <= n)) (PreH44 : (0 <= addc)) (PreH45 : (addc <= 1)) (PreH46 : (0 <= w)) (PreH47 : (out <> 0)) (PreH48 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
.

Definition select_words_partial_solve_wit_4_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (problem_117_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= n)) (PreH25 : (0 <= addc)) (PreH26 : (addc <= 1)) (PreH27 : (0 <= w)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
.

Definition select_words_partial_solve_wit_4 := select_words_partial_solve_wit_4_pure -> select_words_partial_solve_wit_4_aux.

Definition select_words_partial_solve_wit_5 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH20 : (numc = need_pre)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows)))) (PreH23 : (out_size <= i)) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) (PreH30 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
.

Definition select_words_partial_solve_wit_6 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (i: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH20 : (numc = need_pre)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows)))) (PreH23 : (out_size <= i)) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= addc)) (PreH27 : (addc <= 1)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) (PreH30 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
.

Definition select_words_partial_solve_wit_7 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (i: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (len = (i - start ))) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (numc = need_pre)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= addc)) (PreH24 : (addc <= 1)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (i)) )
.

Definition select_words_partial_solve_wit_8_pure := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (0 <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc >= INT_MIN)) (PreH10 : (len >= INT_MIN)) (PreH11 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (0 >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (start < 0)) (PreH19 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH20 : (i < n)) (PreH21 : (0 <= need_pre)) (PreH22 : (need_pre < INT_MAX)) (PreH23 : (valid_string str_l )) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_select_words_input_117 str_l )) (PreH26 : (problem_117_pre_z str_l )) (PreH27 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH28 : (n = (string_length (str_l)))) (PreH29 : (0 <= n)) (PreH30 : (n < INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH34 : (0 <= out_size)) (PreH35 : (out_size = (Zlength (rows)))) (PreH36 : (out_size <= i)) (PreH37 : (0 <= ch)) (PreH38 : (ch <= 127)) (PreH39 : (0 <= len)) (PreH40 : (len <= n)) (PreH41 : (0 <= addc)) (PreH42 : (addc <= 1)) (PreH43 : (0 <= w)) (PreH44 : (out <> 0)) (PreH45 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
).

Definition select_words_partial_solve_wit_8_pure_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (0 <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc >= INT_MIN)) (PreH10 : (len >= INT_MIN)) (PreH11 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (0 >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (start < 0)) (PreH19 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH20 : (i < n)) (PreH21 : (0 <= need_pre)) (PreH22 : (need_pre < INT_MAX)) (PreH23 : (valid_string str_l )) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_select_words_input_117 str_l )) (PreH26 : (problem_117_pre_z str_l )) (PreH27 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH28 : (n = (string_length (str_l)))) (PreH29 : (0 <= n)) (PreH30 : (n < INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH34 : (0 <= out_size)) (PreH35 : (out_size = (Zlength (rows)))) (PreH36 : (out_size <= i)) (PreH37 : (0 <= ch)) (PreH38 : (ch <= 127)) (PreH39 : (0 <= len)) (PreH40 : (len <= n)) (PreH41 : (0 <= addc)) (PreH42 : (addc <= 1)) (PreH43 : (0 <= w)) (PreH44 : (out <> 0)) (PreH45 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_partial_solve_wit_8_pure_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (0 <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc >= INT_MIN)) (PreH10 : (len >= INT_MIN)) (PreH11 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (0 >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (start < 0)) (PreH19 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH20 : (i < n)) (PreH21 : (0 <= need_pre)) (PreH22 : (need_pre < INT_MAX)) (PreH23 : (valid_string str_l )) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_select_words_input_117 str_l )) (PreH26 : (problem_117_pre_z str_l )) (PreH27 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH28 : (n = (string_length (str_l)))) (PreH29 : (0 <= n)) (PreH30 : (n < INT_MAX)) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH34 : (0 <= out_size)) (PreH35 : (out_size = (Zlength (rows)))) (PreH36 : (out_size <= i)) (PreH37 : (0 <= ch)) (PreH38 : (ch <= 127)) (PreH39 : (0 <= len)) (PreH40 : (len <= n)) (PreH41 : (0 <= addc)) (PreH42 : (addc <= 1)) (PreH43 : (0 <= w)) (PreH44 : (out <> 0)) (PreH45 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_partial_solve_wit_8_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start < 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
.

Definition select_words_partial_solve_wit_8 := select_words_partial_solve_wit_8_pure -> select_words_partial_solve_wit_8_aux.

Definition select_words_partial_solve_wit_9_pure := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (numc <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (need_pre <= INT_MAX)) (PreH10 : (addc >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (start >= INT_MIN)) (PreH15 : (numc >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (need_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH22 : (i < n)) (PreH23 : (0 <= need_pre)) (PreH24 : (need_pre < INT_MAX)) (PreH25 : (valid_string str_l )) (PreH26 : (all_ascii str_l )) (PreH27 : (valid_select_words_input_117 str_l )) (PreH28 : (problem_117_pre_z str_l )) (PreH29 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH30 : (n = (string_length (str_l)))) (PreH31 : (0 <= n)) (PreH32 : (n < INT_MAX)) (PreH33 : (0 <= i)) (PreH34 : (i <= n)) (PreH35 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH36 : (0 <= out_size)) (PreH37 : (out_size = (Zlength (rows)))) (PreH38 : (out_size <= i)) (PreH39 : (0 <= ch)) (PreH40 : (ch <= 127)) (PreH41 : (0 <= len)) (PreH42 : (len <= n)) (PreH43 : (0 <= addc)) (PreH44 : (addc <= 1)) (PreH45 : (0 <= w)) (PreH46 : (out <> 0)) (PreH47 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
).

Definition select_words_partial_solve_wit_9_pure_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (numc <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (need_pre <= INT_MAX)) (PreH10 : (addc >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (start >= INT_MIN)) (PreH15 : (numc >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (need_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH22 : (i < n)) (PreH23 : (0 <= need_pre)) (PreH24 : (need_pre < INT_MAX)) (PreH25 : (valid_string str_l )) (PreH26 : (all_ascii str_l )) (PreH27 : (valid_select_words_input_117 str_l )) (PreH28 : (problem_117_pre_z str_l )) (PreH29 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH30 : (n = (string_length (str_l)))) (PreH31 : (0 <= n)) (PreH32 : (n < INT_MAX)) (PreH33 : (0 <= i)) (PreH34 : (i <= n)) (PreH35 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH36 : (0 <= out_size)) (PreH37 : (out_size = (Zlength (rows)))) (PreH38 : (out_size <= i)) (PreH39 : (0 <= ch)) (PreH40 : (ch <= 127)) (PreH41 : (0 <= len)) (PreH42 : (len <= n)) (PreH43 : (0 <= addc)) (PreH44 : (addc <= 1)) (PreH45 : (0 <= w)) (PreH46 : (out <> 0)) (PreH47 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_partial_solve_wit_9_pure_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (numc <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (need_pre <= INT_MAX)) (PreH10 : (addc >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (start >= INT_MIN)) (PreH15 : (numc >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (need_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH22 : (i < n)) (PreH23 : (0 <= need_pre)) (PreH24 : (need_pre < INT_MAX)) (PreH25 : (valid_string str_l )) (PreH26 : (all_ascii str_l )) (PreH27 : (valid_select_words_input_117 str_l )) (PreH28 : (problem_117_pre_z str_l )) (PreH29 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH30 : (n = (string_length (str_l)))) (PreH31 : (0 <= n)) (PreH32 : (n < INT_MAX)) (PreH33 : (0 <= i)) (PreH34 : (i <= n)) (PreH35 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH36 : (0 <= out_size)) (PreH37 : (out_size = (Zlength (rows)))) (PreH38 : (out_size <= i)) (PreH39 : (0 <= ch)) (PreH40 : (ch <= 127)) (PreH41 : (0 <= len)) (PreH42 : (len <= n)) (PreH43 : (0 <= addc)) (PreH44 : (addc <= 1)) (PreH45 : (0 <= w)) (PreH46 : (out <> 0)) (PreH47 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_partial_solve_wit_9_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (data: Z) (out: Z) (w: Z) (addc: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (numc: Z) (rows: (@list (@list Z))) (i: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= need_pre)) (PreH5 : (need_pre < INT_MAX)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_select_words_input_117 str_l )) (PreH9 : (problem_117_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (select_scan_state_117 str_l i start numc need_pre rows )) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (0 <= w)) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
.

Definition select_words_partial_solve_wit_9 := select_words_partial_solve_wit_9_pure -> select_words_partial_solve_wit_9_aux.

Definition select_words_partial_solve_wit_10_pure := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : ((n - start ) <= INT_MAX)) (PreH3 : (ch <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (numc <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc >= INT_MIN)) (PreH10 : ((n - start ) >= INT_MIN)) (PreH11 : (ch >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : (numc >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (numc = need_pre)) (PreH19 : (start >= 0)) (PreH20 : (0 <= need_pre)) (PreH21 : (need_pre < INT_MAX)) (PreH22 : (valid_string str_l )) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_select_words_input_117 str_l )) (PreH25 : (problem_117_pre_z str_l )) (PreH26 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH27 : (n = (string_length (str_l)))) (PreH28 : (0 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH31 : (0 <= out_size)) (PreH32 : (out_size = (Zlength (rows)))) (PreH33 : (out_size <= n)) (PreH34 : (0 <= ch)) (PreH35 : (ch <= 127)) (PreH36 : (0 <= len)) (PreH37 : (len <= n)) (PreH38 : (0 <= addc)) (PreH39 : (addc <= 1)) (PreH40 : (0 <= w)) (PreH41 : (out <> 0)) (PreH42 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
).

Definition select_words_partial_solve_wit_10_pure_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (addc <= INT_MAX)) (PreH2 : ((n - start ) <= INT_MAX)) (PreH3 : (ch <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (numc <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc >= INT_MIN)) (PreH10 : ((n - start ) >= INT_MIN)) (PreH11 : (ch >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : (numc >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (numc = need_pre)) (PreH19 : (start >= 0)) (PreH20 : (0 <= need_pre)) (PreH21 : (need_pre < INT_MAX)) (PreH22 : (valid_string str_l )) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_select_words_input_117 str_l )) (PreH25 : (problem_117_pre_z str_l )) (PreH26 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH27 : (n = (string_length (str_l)))) (PreH28 : (0 <= n)) (PreH29 : (n < INT_MAX)) (PreH30 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH31 : (0 <= out_size)) (PreH32 : (out_size = (Zlength (rows)))) (PreH33 : (out_size <= n)) (PreH34 : (0 <= ch)) (PreH35 : (ch <= 127)) (PreH36 : (0 <= len)) (PreH37 : (len <= n)) (PreH38 : (0 <= addc)) (PreH39 : (addc <= 1)) (PreH40 : (0 <= w)) (PreH41 : (out <> 0)) (PreH42 : (data <> 0)) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
.

Definition select_words_partial_solve_wit_10_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (numc: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (addc: Z) (w: Z) (out: Z) (data: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : (0 <= need_pre)) (PreH4 : (need_pre < INT_MAX)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_select_words_input_117 str_l )) (PreH8 : (problem_117_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size <= n)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (0 <= w)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (start >= 0) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (0 <= w) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
.

Definition select_words_partial_solve_wit_10 := select_words_partial_solve_wit_10_pure -> select_words_partial_solve_wit_10_aux.

Definition select_words_partial_solve_wit_11 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= k)) (PreH16 : (k <= len)) (PreH17 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH18 : (numc = need_pre)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size <= n)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) (PreH28 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
.

Definition select_words_partial_solve_wit_12 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (w: Z) (data: Z) (out: Z) (addc: Z) (ch: Z) (out_size: Z) (numc: Z) (rows: (@list (@list Z))) (k: Z) (len: Z) (start: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= need_pre)) (PreH3 : (need_pre < INT_MAX)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_select_words_input_117 str_l )) (PreH7 : (problem_117_pre_z str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= k)) (PreH16 : (k <= len)) (PreH17 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH18 : (numc = need_pre)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size <= n)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= addc)) (PreH25 : (addc <= 1)) (PreH26 : (out <> 0)) (PreH27 : (data <> 0)) (PreH28 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w k (word_payload_117 (str_l) (start) ((start + k ))) )
.

Definition select_words_partial_solve_wit_13 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (start: Z) (len: Z) (numc: Z) (out_size: Z) (ch: Z) (addc: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= need_pre)) (PreH2 : (need_pre < INT_MAX)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_select_words_input_117 str_l )) (PreH6 : (problem_117_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= start)) (PreH12 : (start < n)) (PreH13 : (len = (n - start ))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre rows )) (PreH15 : (numc = need_pre)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : (out_size <= n)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= addc)) (PreH22 : (addc <= 1)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_select_words_input_117 str_l ) ” 
  &&  “ (problem_117_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre rows ) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= addc) ” 
  &&  “ (addc <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (select_words_rows_heap_117 output_ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_117 (str_l) (start) (n)) )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_is_consonant_char_safety_wit_1 : is_consonant_char_safety_wit_1.
Axiom proof_of_is_consonant_char_safety_wit_2 : is_consonant_char_safety_wit_2.
Axiom proof_of_is_consonant_char_safety_wit_3 : is_consonant_char_safety_wit_3.
Axiom proof_of_is_consonant_char_safety_wit_4 : is_consonant_char_safety_wit_4.
Axiom proof_of_is_consonant_char_safety_wit_5 : is_consonant_char_safety_wit_5.
Axiom proof_of_is_consonant_char_safety_wit_6 : is_consonant_char_safety_wit_6.
Axiom proof_of_is_consonant_char_safety_wit_7 : is_consonant_char_safety_wit_7.
Axiom proof_of_is_consonant_char_safety_wit_8 : is_consonant_char_safety_wit_8.
Axiom proof_of_is_consonant_char_safety_wit_9 : is_consonant_char_safety_wit_9.
Axiom proof_of_is_consonant_char_safety_wit_10 : is_consonant_char_safety_wit_10.
Axiom proof_of_is_consonant_char_safety_wit_11 : is_consonant_char_safety_wit_11.
Axiom proof_of_is_consonant_char_safety_wit_12 : is_consonant_char_safety_wit_12.
Axiom proof_of_is_consonant_char_safety_wit_13 : is_consonant_char_safety_wit_13.
Axiom proof_of_is_consonant_char_safety_wit_14 : is_consonant_char_safety_wit_14.
Axiom proof_of_is_consonant_char_safety_wit_15 : is_consonant_char_safety_wit_15.
Axiom proof_of_is_consonant_char_safety_wit_16 : is_consonant_char_safety_wit_16.
Axiom proof_of_is_consonant_char_safety_wit_17 : is_consonant_char_safety_wit_17.
Axiom proof_of_is_consonant_char_safety_wit_18 : is_consonant_char_safety_wit_18.
Axiom proof_of_is_consonant_char_safety_wit_19 : is_consonant_char_safety_wit_19.
Axiom proof_of_is_consonant_char_safety_wit_20 : is_consonant_char_safety_wit_20.
Axiom proof_of_is_consonant_char_safety_wit_21 : is_consonant_char_safety_wit_21.
Axiom proof_of_is_consonant_char_safety_wit_22 : is_consonant_char_safety_wit_22.
Axiom proof_of_is_consonant_char_safety_wit_23 : is_consonant_char_safety_wit_23.
Axiom proof_of_is_consonant_char_safety_wit_24 : is_consonant_char_safety_wit_24.
Axiom proof_of_is_consonant_char_safety_wit_25 : is_consonant_char_safety_wit_25.
Axiom proof_of_is_consonant_char_safety_wit_26 : is_consonant_char_safety_wit_26.
Axiom proof_of_is_consonant_char_safety_wit_27 : is_consonant_char_safety_wit_27.
Axiom proof_of_is_consonant_char_safety_wit_28 : is_consonant_char_safety_wit_28.
Axiom proof_of_is_consonant_char_safety_wit_29 : is_consonant_char_safety_wit_29.
Axiom proof_of_is_consonant_char_safety_wit_30 : is_consonant_char_safety_wit_30.
Axiom proof_of_is_consonant_char_safety_wit_31 : is_consonant_char_safety_wit_31.
Axiom proof_of_is_consonant_char_safety_wit_32 : is_consonant_char_safety_wit_32.
Axiom proof_of_is_consonant_char_safety_wit_33 : is_consonant_char_safety_wit_33.
Axiom proof_of_is_consonant_char_safety_wit_34 : is_consonant_char_safety_wit_34.
Axiom proof_of_is_consonant_char_safety_wit_35 : is_consonant_char_safety_wit_35.
Axiom proof_of_is_consonant_char_safety_wit_36 : is_consonant_char_safety_wit_36.
Axiom proof_of_is_consonant_char_safety_wit_37 : is_consonant_char_safety_wit_37.
Axiom proof_of_is_consonant_char_safety_wit_38 : is_consonant_char_safety_wit_38.
Axiom proof_of_is_consonant_char_safety_wit_39 : is_consonant_char_safety_wit_39.
Axiom proof_of_is_consonant_char_safety_wit_40 : is_consonant_char_safety_wit_40.
Axiom proof_of_is_consonant_char_safety_wit_41 : is_consonant_char_safety_wit_41.
Axiom proof_of_is_consonant_char_safety_wit_42 : is_consonant_char_safety_wit_42.
Axiom proof_of_is_consonant_char_safety_wit_43 : is_consonant_char_safety_wit_43.
Axiom proof_of_is_consonant_char_safety_wit_44 : is_consonant_char_safety_wit_44.
Axiom proof_of_is_consonant_char_safety_wit_45 : is_consonant_char_safety_wit_45.
Axiom proof_of_is_consonant_char_safety_wit_46 : is_consonant_char_safety_wit_46.
Axiom proof_of_is_consonant_char_safety_wit_47 : is_consonant_char_safety_wit_47.
Axiom proof_of_is_consonant_char_safety_wit_48 : is_consonant_char_safety_wit_48.
Axiom proof_of_is_consonant_char_safety_wit_49 : is_consonant_char_safety_wit_49.
Axiom proof_of_is_consonant_char_safety_wit_50 : is_consonant_char_safety_wit_50.
Axiom proof_of_is_consonant_char_safety_wit_51 : is_consonant_char_safety_wit_51.
Axiom proof_of_is_consonant_char_return_wit_1 : is_consonant_char_return_wit_1.
Axiom proof_of_is_consonant_char_return_wit_2 : is_consonant_char_return_wit_2.
Axiom proof_of_is_consonant_char_return_wit_3 : is_consonant_char_return_wit_3.
Axiom proof_of_is_consonant_char_return_wit_4 : is_consonant_char_return_wit_4.
Axiom proof_of_is_consonant_char_return_wit_5 : is_consonant_char_return_wit_5.
Axiom proof_of_is_consonant_char_return_wit_6 : is_consonant_char_return_wit_6.
Axiom proof_of_is_consonant_char_return_wit_7 : is_consonant_char_return_wit_7.
Axiom proof_of_is_consonant_char_return_wit_8 : is_consonant_char_return_wit_8.
Axiom proof_of_is_consonant_char_return_wit_9 : is_consonant_char_return_wit_9.
Axiom proof_of_is_consonant_char_return_wit_10 : is_consonant_char_return_wit_10.
Axiom proof_of_is_consonant_char_return_wit_11 : is_consonant_char_return_wit_11.
Axiom proof_of_is_consonant_char_return_wit_12 : is_consonant_char_return_wit_12.
Axiom proof_of_is_consonant_char_return_wit_13 : is_consonant_char_return_wit_13.
Axiom proof_of_is_consonant_char_return_wit_14 : is_consonant_char_return_wit_14.
Axiom proof_of_is_consonant_char_return_wit_15 : is_consonant_char_return_wit_15.
Axiom proof_of_select_words_safety_wit_1 : select_words_safety_wit_1.
Axiom proof_of_select_words_safety_wit_2 : select_words_safety_wit_2.
Axiom proof_of_select_words_safety_wit_3 : select_words_safety_wit_3.
Axiom proof_of_select_words_safety_wit_4 : select_words_safety_wit_4.
Axiom proof_of_select_words_safety_wit_5 : select_words_safety_wit_5.
Axiom proof_of_select_words_safety_wit_6 : select_words_safety_wit_6.
Axiom proof_of_select_words_safety_wit_7 : select_words_safety_wit_7.
Axiom proof_of_select_words_safety_wit_8 : select_words_safety_wit_8.
Axiom proof_of_select_words_safety_wit_9 : select_words_safety_wit_9.
Axiom proof_of_select_words_safety_wit_10 : select_words_safety_wit_10.
Axiom proof_of_select_words_safety_wit_11 : select_words_safety_wit_11.
Axiom proof_of_select_words_safety_wit_12 : select_words_safety_wit_12.
Axiom proof_of_select_words_safety_wit_13 : select_words_safety_wit_13.
Axiom proof_of_select_words_safety_wit_14 : select_words_safety_wit_14.
Axiom proof_of_select_words_safety_wit_15 : select_words_safety_wit_15.
Axiom proof_of_select_words_safety_wit_16 : select_words_safety_wit_16.
Axiom proof_of_select_words_safety_wit_17 : select_words_safety_wit_17.
Axiom proof_of_select_words_safety_wit_18 : select_words_safety_wit_18.
Axiom proof_of_select_words_safety_wit_19 : select_words_safety_wit_19.
Axiom proof_of_select_words_safety_wit_20 : select_words_safety_wit_20.
Axiom proof_of_select_words_safety_wit_21 : select_words_safety_wit_21.
Axiom proof_of_select_words_safety_wit_22 : select_words_safety_wit_22.
Axiom proof_of_select_words_safety_wit_23 : select_words_safety_wit_23.
Axiom proof_of_select_words_safety_wit_24 : select_words_safety_wit_24.
Axiom proof_of_select_words_safety_wit_25 : select_words_safety_wit_25.
Axiom proof_of_select_words_safety_wit_26 : select_words_safety_wit_26.
Axiom proof_of_select_words_safety_wit_27 : select_words_safety_wit_27.
Axiom proof_of_select_words_safety_wit_28 : select_words_safety_wit_28.
Axiom proof_of_select_words_safety_wit_29 : select_words_safety_wit_29.
Axiom proof_of_select_words_safety_wit_30 : select_words_safety_wit_30.
Axiom proof_of_select_words_safety_wit_31 : select_words_safety_wit_31.
Axiom proof_of_select_words_safety_wit_32 : select_words_safety_wit_32.
Axiom proof_of_select_words_safety_wit_33 : select_words_safety_wit_33.
Axiom proof_of_select_words_safety_wit_34 : select_words_safety_wit_34.
Axiom proof_of_select_words_safety_wit_35 : select_words_safety_wit_35.
Axiom proof_of_select_words_safety_wit_36 : select_words_safety_wit_36.
Axiom proof_of_select_words_safety_wit_37 : select_words_safety_wit_37.
Axiom proof_of_select_words_safety_wit_38 : select_words_safety_wit_38.
Axiom proof_of_select_words_safety_wit_39 : select_words_safety_wit_39.
Axiom proof_of_select_words_safety_wit_40 : select_words_safety_wit_40.
Axiom proof_of_select_words_safety_wit_41 : select_words_safety_wit_41.
Axiom proof_of_select_words_safety_wit_42 : select_words_safety_wit_42.
Axiom proof_of_select_words_safety_wit_43 : select_words_safety_wit_43.
Axiom proof_of_select_words_safety_wit_44 : select_words_safety_wit_44.
Axiom proof_of_select_words_safety_wit_45 : select_words_safety_wit_45.
Axiom proof_of_select_words_safety_wit_46 : select_words_safety_wit_46.
Axiom proof_of_select_words_safety_wit_47 : select_words_safety_wit_47.
Axiom proof_of_select_words_safety_wit_48 : select_words_safety_wit_48.
Axiom proof_of_select_words_safety_wit_49 : select_words_safety_wit_49.
Axiom proof_of_select_words_safety_wit_50 : select_words_safety_wit_50.
Axiom proof_of_select_words_safety_wit_51 : select_words_safety_wit_51.
Axiom proof_of_select_words_safety_wit_52 : select_words_safety_wit_52.
Axiom proof_of_select_words_safety_wit_53 : select_words_safety_wit_53.
Axiom proof_of_select_words_safety_wit_54 : select_words_safety_wit_54.
Axiom proof_of_select_words_safety_wit_55 : select_words_safety_wit_55.
Axiom proof_of_select_words_safety_wit_56 : select_words_safety_wit_56.
Axiom proof_of_select_words_safety_wit_57 : select_words_safety_wit_57.
Axiom proof_of_select_words_safety_wit_58 : select_words_safety_wit_58.
Axiom proof_of_select_words_safety_wit_59 : select_words_safety_wit_59.
Axiom proof_of_select_words_safety_wit_60 : select_words_safety_wit_60.
Axiom proof_of_select_words_safety_wit_61 : select_words_safety_wit_61.
Axiom proof_of_select_words_safety_wit_62 : select_words_safety_wit_62.
Axiom proof_of_select_words_entail_wit_1 : select_words_entail_wit_1.
Axiom proof_of_select_words_entail_wit_2 : select_words_entail_wit_2.
Axiom proof_of_select_words_entail_wit_3 : select_words_entail_wit_3.
Axiom proof_of_select_words_entail_wit_4 : select_words_entail_wit_4.
Axiom proof_of_select_words_entail_wit_5 : select_words_entail_wit_5.
Axiom proof_of_select_words_entail_wit_6 : select_words_entail_wit_6.
Axiom proof_of_select_words_entail_wit_7 : select_words_entail_wit_7.
Axiom proof_of_select_words_entail_wit_8 : select_words_entail_wit_8.
Axiom proof_of_select_words_entail_wit_9_1 : select_words_entail_wit_9_1.
Axiom proof_of_select_words_entail_wit_9_2 : select_words_entail_wit_9_2.
Axiom proof_of_select_words_entail_wit_9_3 : select_words_entail_wit_9_3.
Axiom proof_of_select_words_entail_wit_9_4 : select_words_entail_wit_9_4.
Axiom proof_of_select_words_entail_wit_10_1 : select_words_entail_wit_10_1.
Axiom proof_of_select_words_entail_wit_10_2 : select_words_entail_wit_10_2.
Axiom proof_of_select_words_entail_wit_10_3 : select_words_entail_wit_10_3.
Axiom proof_of_select_words_entail_wit_10_4 : select_words_entail_wit_10_4.
Axiom proof_of_select_words_entail_wit_11 : select_words_entail_wit_11.
Axiom proof_of_select_words_entail_wit_12 : select_words_entail_wit_12.
Axiom proof_of_select_words_entail_wit_13 : select_words_entail_wit_13.
Axiom proof_of_select_words_entail_wit_14 : select_words_entail_wit_14.
Axiom proof_of_select_words_entail_wit_15 : select_words_entail_wit_15.
Axiom proof_of_select_words_entail_wit_16_1 : select_words_entail_wit_16_1.
Axiom proof_of_select_words_entail_wit_16_2 : select_words_entail_wit_16_2.
Axiom proof_of_select_words_entail_wit_16_3 : select_words_entail_wit_16_3.
Axiom proof_of_select_words_return_wit_1 : select_words_return_wit_1.
Axiom proof_of_select_words_partial_solve_wit_1_pure : select_words_partial_solve_wit_1_pure.
Axiom proof_of_select_words_partial_solve_wit_1 : select_words_partial_solve_wit_1.
Axiom proof_of_select_words_partial_solve_wit_2 : select_words_partial_solve_wit_2.
Axiom proof_of_select_words_partial_solve_wit_3_pure : select_words_partial_solve_wit_3_pure.
Axiom proof_of_select_words_partial_solve_wit_3 : select_words_partial_solve_wit_3.
Axiom proof_of_select_words_partial_solve_wit_4_pure : select_words_partial_solve_wit_4_pure.
Axiom proof_of_select_words_partial_solve_wit_4 : select_words_partial_solve_wit_4.
Axiom proof_of_select_words_partial_solve_wit_5 : select_words_partial_solve_wit_5.
Axiom proof_of_select_words_partial_solve_wit_6 : select_words_partial_solve_wit_6.
Axiom proof_of_select_words_partial_solve_wit_7 : select_words_partial_solve_wit_7.
Axiom proof_of_select_words_partial_solve_wit_8_pure : select_words_partial_solve_wit_8_pure.
Axiom proof_of_select_words_partial_solve_wit_8 : select_words_partial_solve_wit_8.
Axiom proof_of_select_words_partial_solve_wit_9_pure : select_words_partial_solve_wit_9_pure.
Axiom proof_of_select_words_partial_solve_wit_9 : select_words_partial_solve_wit_9.
Axiom proof_of_select_words_partial_solve_wit_10_pure : select_words_partial_solve_wit_10_pure.
Axiom proof_of_select_words_partial_solve_wit_10 : select_words_partial_solve_wit_10.
Axiom proof_of_select_words_partial_solve_wit_11 : select_words_partial_solve_wit_11.
Axiom proof_of_select_words_partial_solve_wit_12 : select_words_partial_solve_wit_12.
Axiom proof_of_select_words_partial_solve_wit_13 : select_words_partial_solve_wit_13.

End VC_Correct.
